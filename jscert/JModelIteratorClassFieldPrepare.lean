import JModelIteratorClassFieldAllocate

/-!
The eager receiver relation fixes every constructor transition. The lazy relation permits a wider intermediate boundary, recorded separately.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorClassFields
open Test262 Objects
open AsyncMachine (Ends relation)
open Assignment.Closing (Hooks)
open Iteration (Record)
open Flow.Linear (Code effect sequence continue_eq fetch insist emit emit_effect
  store store_iff store_read store_write store_bind store_then store_test store_fetch)
open IteratorTrace (Memory Cell root data localValue)
open IteratorPlan (Method staticRead)
open GeneratorMeta (V key)
open Iteration.Guard (Context Limit)
open Iteration.Helper (Request)
open IteratorTrace (Response required expose)
variable {ops : Hooks Cell} {cx : Context Cell} {m : Method} {k : Option Limit}
  {r : Record} {self arg : V} {seed : Option V} {fuel : Nat} {h t : Memory}
  {result : Objects.Completion V} {i : ObjectId}
open IteratorClosure (Field closedKey on inspect)
open IteratorConsumerVM (static_prototype)
open IteratorLimits (construct construct_eq)
variable {f : Option Field} {c j : ObjectId} {call : Calls Cell} {v : V} {b : Option Bool}
def prepare (f : Option Field) := (declare f).bind fun c => create c f

theorem prepared_iff :
    Ends (prepare f) h i t ↔ IteratorClosure.Prepared h f i t := by
  rw [prepare,AsyncMachine.bind]
  constructor
  · rintro ⟨c,ready,defined,made⟩
    obtain ⟨u,p,o,derived,proto,node,rfl⟩ := declared.mp defined
    obtain ⟨mid,ran,set⟩ := create_iff.mp made
    exact ⟨c,u,p,o,mid,derived,proto,node,instance_iff.mp ran,initialized.mp set⟩
  · rintro ⟨c,u,p,o,mid,derived,proto,node,ran,set⟩
    exact ⟨c,_,declared.mpr ⟨u,p,o,derived,proto,node,rfl⟩,
      create_iff.mpr ⟨mid,instance_iff.mpr ran,initialized.mpr set⟩⟩

def Boundary (h : Memory) (c : ObjectId) (f : Option Field) (i : ObjectId) (t : Memory) :=
  ∃ u : Memory, ∃ p, IteratorShape.readPrototype h c = some p ∧ h.node i = none ∧
    u.node i = some {prototype := some p} ∧ Ends (initField i f) u () t

theorem boundary_iff :
    Boundary h c f i t ↔ IteratorLazy.Created h c f i t :=
  exists_congr fun _ => exists_congr fun _ => and_congr static_prototype.symm
    (and_congr Iff.rfl (and_congr Iff.rfl initialized))

theorem preserve (ran : Ends (create c f) h i t) : Boundary h c f i t := by
  rw [relation,Flow.Linear.runs_iff,create_eq] at ran
  exact boundary_iff.mpr (IteratorLazy.created ran)

end JsProof.JSCert.Registered.IteratorClassFields
