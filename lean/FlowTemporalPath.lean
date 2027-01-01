import FlowTemporalBind
import FlowTemporalLookup

/-!
Resolve a Temporal path from the objects actually read. Intermediate
constructor and prototype identities are discovered during execution,
including in worlds without a pre-installed set of intrinsics.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalWorld
open Objects Objects.Temporal TemporalBuiltin
open GeneratorMeta (V key)
open IntrinsicOwn (Reads)
open Flow (Runs)

variable {S : Type} {sys : Machine S} {w t : World S} {strict : Bool}
  {global : Object} {root i j : ObjectId} {k : Key} {target : Target}

def objectAt (i : ObjectId) (k : Key) : Code S ObjectId :=
  (load i k).bind fun
    | .object j => .done j
    | _ => .blocked "expected an object on the Temporal path"

theorem objectAt_iff :
    Runs sys (objectAt i k) w j t ↔ Reads w.heap i k (.object j) ∧ w = t := by
  rw [objectAt,Runs.bind_iff]
  constructor
  · rintro ⟨v,_,got,final⟩
    obtain ⟨known,rfl⟩ := load_iff.mp got
    cases v <;> cases final
    exact ⟨known,rfl⟩
  · rintro ⟨known,rfl⟩
    exact ⟨_,_,loaded known,.done⟩

theorem object_step {A : Type} {next : ObjectId → Code S A} {out : A} :
    Runs sys ((objectAt i k).bind next) w out t ↔
      ∃ j, Reads w.heap i k (.object j) ∧ Runs sys (next j) w out t := by
  rw [Runs.bind_iff]
  constructor
  · rintro ⟨_,_,got,tail⟩
    obtain ⟨read,rfl⟩ := objectAt_iff.mp got
    exact ⟨_,read,tail⟩
  · rintro ⟨_,read,tail⟩
    exact ⟨_,_,objectAt_iff.mpr ⟨read,rfl⟩,tail⟩

def path (strict : Bool) (global : Object) (root i : ObjectId) : Target → Code S Unit
  | .now => slot root (key "Now") (.object i)
  | .ctor x => slot root (key x) (.object i)
  | .method x false name =>
    (objectAt root (key x)).bind fun j => slot j (key name) (.object i)
  | .method x true name =>
    (objectAt root (key x)).bind fun j =>
      (objectAt j (key "prototype")).bind fun u => slot u (key name) (.object i)
  | .instanceProto x =>
    (objectAt root (key x)).bind fun j =>
      seq (binding strict global x j) (slot j (key "prototype") (.object i))

theorem path_iff : Runs sys (path strict global root i target) w () t ↔
    Resolved strict w.heap root i target ∧ w = t := by
  constructor
  · intro run
    cases target with
    | now =>
      obtain ⟨read,eq⟩ := checked_iff.mp run
      exact ⟨.now read,eq⟩
    | ctor =>
      obtain ⟨read,eq⟩ := checked_iff.mp run
      exact ⟨.ctor read,eq⟩
    | method _ proto =>
      cases proto with
      | false =>
        obtain ⟨_,one,next⟩ := object_step.mp run
        obtain ⟨two,eq⟩ := checked_iff.mp next
        exact ⟨.method one two,eq⟩
      | true =>
        obtain ⟨_,one,next⟩ := object_step.mp run
        obtain ⟨_,two,last⟩ := object_step.mp next
        obtain ⟨three,eq⟩ := checked_iff.mp last
        exact ⟨.member one two three,eq⟩
    | instanceProto =>
      obtain ⟨_,one,next⟩ := object_step.mp run
      obtain ⟨_,two,last⟩ := seq_iff.mp next
      obtain ⟨bound,rfl⟩ := binding_iff.mp two
      obtain ⟨three,eq⟩ := checked_iff.mp last
      exact ⟨.instanceProto one bound three,eq⟩
  · rintro ⟨ok,rfl⟩
    cases ok with
    | now read | ctor read => exact slot_ok read
    | method one two => exact object_step.mpr ⟨_,one,slot_ok two⟩
    | member one two three =>
      exact object_step.mpr ⟨_,one,object_step.mpr ⟨_,two,slot_ok three⟩⟩
    | instanceProto one bound three =>
      exact object_step.mpr ⟨_,one,seq_iff.mpr
        ⟨_,binding_iff.mpr ⟨bound,rfl⟩,slot_ok three⟩⟩

theorem path_step {A : Type} {f : Code S A} {out : A} :
    Runs sys (seq (path strict global root i target) f) w out t ↔
      Resolved strict w.heap root i target ∧ Runs sys f w out t := by
  rw [seq_iff]
  constructor
  · rintro ⟨_,got,tail⟩
    obtain ⟨resolved,rfl⟩ := path_iff.mp got
    exact ⟨resolved,tail⟩
  · rintro ⟨resolved,tail⟩
    exact ⟨_,path_iff.mpr ⟨resolved,rfl⟩,tail⟩

end JsProof.Test262.TemporalWorld
