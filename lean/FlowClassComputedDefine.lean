import FlowClassLayout
import Test262ComputedInstall

/-!
Method identity allocation precedes descriptor installation. Accessor
descriptors preserve their earlier complementary half. Field arrows
also allocate fresh identities before creating their data property.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.ComputedFlow
open Values Objects WithComputed
open Flow (Plan Runs)
open ClassFlow (Dispatch Reply ProgramStep)

open ClassFlow (machine fetch allocate_step)

def put (target : ObjectId) (key : Key)
    (descriptor : Option Descriptor → Descriptor) : ProgramStep Unit :=
  fetch (fun h => h.node target) fun o =>
  .read fun h =>
  .write (h.setNode target (o.put key (descriptor (o.own key)))) (.done ())

theorem put_iff {target : ObjectId} {key : Key}
    {descriptor : Option Descriptor → Descriptor} {h t : Store} :
    Runs machine (put target key descriptor) h () t ↔
      ∃ o, h.node target = some o ∧ h.setNode target (o.put key (descriptor (o.own key))) = t := by
  rw [put,fetch,Runs.read_iff,ClassFlow.choose_iff]
  constructor
  · rintro ⟨o,node,run⟩
    rw [Runs.read_iff,Runs.write_iff,Runs.done_iff] at run
    exact ⟨o,node,run.2⟩
  · rintro ⟨o,node,rfl⟩
    exact ⟨o,node,.read (.write .done)⟩

def method (owner target : ObjectId) (key : Key) (kind : Method) (b : Body)
    (enumerable : Bool) : ProgramStep Unit :=
  (.action (fun h => some (allocateCode owner b h)) "allocate method" : ProgramStep _).bind fun i =>
    put target key (kind.descriptor i enumerable)

theorem method_iff {owner target : ObjectId} {key : Key} {kind : Method} {b : Body}
    {enumerable : Bool} {h t : Store} :
    Runs machine (method owner target key kind b enumerable) h () t ↔
      putMethod h owner target key kind b enumerable = some t := by
  rw [method,allocate_step,put_iff,putMethod]
  dsimp only
  cases (allocateCode owner b h).2.node target with
  | none => exact ⟨fun ⟨_,bad,_⟩ => (by cases bad),fun bad => by cases bad⟩
  | some o =>
    constructor
    · rintro ⟨_,eq,rfl⟩; cases eq; rfl
    · intro ok; exact ⟨_,rfl,Option.some.inj ok⟩

def field (owner target : ObjectId) (p : Pending) : ProgramStep Unit :=
  match p.value with
  | .constant c => put target p.key (fun _ => .fresh (.primitive c.datum))
  | .arrow c =>
    (.action (fun h => some (allocateCode owner (constantBody c) h))
        "allocate field arrow" : ProgramStep _).bind fun i =>
      put target p.key (fun _ => .fresh (.object i))

private theorem put_field {s t : Store} {target : ObjectId} {key : Key} {v : Objects.Value} :
    Runs machine (put target key (fun _ => .fresh v)) s () t ↔
      (do let o ← s.node target; return s.setNode target (o.put key (.fresh v))) = some t := by
  rw [put_iff]
  cases s.node target with
  | none => exact ⟨fun ⟨_,bad,_⟩ => (by cases bad),fun bad => by cases bad⟩
  | some o =>
    constructor
    · rintro ⟨_,eq,rfl⟩; cases eq; rfl
    · intro ok; exact ⟨_,rfl,Option.some.inj ok⟩

theorem field_iff {owner target : ObjectId} {p : Pending} {h t : Store} :
    Runs machine (field owner target p) h () t ↔
      putField h owner target p = some t := by
  rw [field,putField]
  cases p.value with
  | constant => exact put_field
  | arrow => dsimp only; rw [allocate_step]; exact put_field

def install (owner target : ObjectId) : List Pending → ProgramStep Unit
  | [] => .done ()
  | p::ps => (field owner target p).bind fun _ => install owner target ps

theorem install_iff {owner target : ObjectId} {ps : List Pending} {h t : Store} :
    Runs machine (install owner target ps) h () t ↔ fields owner target h ps = some t := by
  induction ps generalizing h with
  | nil => rw [install,fields,Runs.done_iff,and_iff_right rfl,Option.some.injEq]
  | cons p ps ih =>
    rw [install,fields,Runs.bind_iff]
    constructor
    · rintro ⟨_,_,first,tail⟩
      rw [field_iff.mp first]
      exact ih.mp tail
    · cases head : putField h owner target p with
      | none => intro bad; cases bad
      | some u => exact fun ok => ⟨(),u,field_iff.mpr head,ih.mpr ok⟩

end JsProof.Test262.Classes.ComputedFlow
