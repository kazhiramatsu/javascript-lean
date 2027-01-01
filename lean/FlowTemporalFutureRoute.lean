import Test262TemporalFuture
import FlowTemporalInvalidMember
import FlowTemporalPath

/-!
Shared receiver construction and callee lookup for the calendar profiles.
A member call additionally reads the function from its receiver.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalFutureComposition
open Objects Objects.Temporal TemporalFuture
open TemporalInvalid (Realm Ready text)
open GeneratorMeta (V key ascii)
open Values (Text Number)
open TemporalConstruct (Input Literal)
open TemporalWorld (Code Machine Trace seq seq_iff ensure ensure_iff trace_iff bind_iff
  checkAt checkAt_iff path path_iff binding binding_iff)
open TemporalInvalidComposition (test_step)
open Flow (Runs)
variable {S : Type} {w t u z h : World S} {r : Realm} {p : TemporalFuture.Program}
  {strict : Bool} {sys : Machine S} {i j k n m : Nat} {global : Object}
  {x : Text} {args : List V} {f : Family} {v : Payload} {env : CalendarId.Host}


def setup (r : Realm) : Option Input → Code S ObjectId
  | none => .done 0
  | some input => TemporalInvalidComposition.construct r input

theorem setup_iff {input : Option Input} :
    Runs sys (setup r input) w i t ↔ Setup r w input i t := by
  cases input with
  | none =>
    exact ⟨fun run => by cases run; exact .empty,fun run => by cases run;exact .done⟩
  | some _ =>
    exact ⟨fun run => .bind (TemporalInvalidComposition.construct_iff.mp run),
      fun h => by cases h with | bind made => exact TemporalInvalidComposition.construct_iff.mpr made⟩

theorem setup_frame {input : Option Input} (h : Setup r w input i t) : w.extendsHeap t := by
  cases h with
  | empty => exact World.unchanged _
  | bind made => exact TemporalInvalidComposition.construction_preserves made

def lookup (r : Realm) (p : TemporalFuture.Program) (i : ObjectId) : Code S Unit :=
  if p.op.member then checkAt 2 i (key p.op.name) (.object r.fn) else .done ()

theorem lookup_iff : Runs sys (lookup r p i) w () t ↔
    (p.op.member = true → ∀ call,
      Get call w.heap i (key p.op.name) (.object i) 2 (.normal (.object r.fn),w.heap)) ∧ w = t := by
  unfold lookup
  cases p.op.member with
  | true =>
    rw [ite_eq_left rfl,checkAt_iff]
    exact ⟨fun ⟨ok,eq⟩ => ⟨fun _ => ok,eq⟩,fun ⟨ok,eq⟩ => ⟨ok rfl,eq⟩⟩
  | false =>
    rw [ite_eq_right Bool.false_ne_true]
    exact ⟨fun run => by cases run;exact ⟨fun bad => False.elim (Bool.false_ne_true bad),rfl⟩,
      fun ⟨_,eq⟩ => by cases eq;exact .done⟩

def resolve (strict : Bool) (global : Object) (r : Realm) (p : TemporalFuture.Program)
    (i : ObjectId) : Code S Unit :=
  seq (path strict global r.root (callee r p) (target p.family p.op)) <|
    seq (ensure (r.calls (callee r p))) (lookup r p i)

theorem resolve_iff : Runs sys (resolve strict global r p i) w () t ↔
    Resolved strict r p i w ∧ w = t := by
  rw [resolve,seq_iff]
  constructor
  · rintro ⟨u,seen,rest⟩
    obtain ⟨ok,rfl⟩ := path_iff.mp seen
    obtain ⟨fn,next⟩ := test_step.mp rest
    obtain ⟨member,rfl⟩ := lookup_iff.mp next
    exact ⟨⟨ok,fn,member⟩,rfl⟩
  · rintro ⟨⟨seen,fn,member⟩,rfl⟩
    exact ⟨w,path_iff.mpr ⟨seen,rfl⟩,test_step.mpr ⟨fn,lookup_iff.mpr ⟨member,rfl⟩⟩⟩

end JsProof.Test262.TemporalFutureComposition
