import JModelIteratorInputsReceive

/-!
A local method read through an identity getter can return the required intrinsic address unchanged. This synthetic heap is separate from the source startup realm.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorInputVM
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
open IteratorTrace (Response required expose)
variable {ops : Hooks Cell} {cx : Context Cell} {m : Method} {k : Option Limit}
  {r : Record} {self arg : V} {seed : Option V} {fuel : Nat} {h t : Memory}
  {result : Objects.Completion V} {i : ObjectId}
open IteratorInputs (Atom Request Wanted Statement first second hooks)
open IteratorApply (heap demand demand_iff dispatch dispatch_iff)
open IteratorPlan (iterProto)
variable {q : Request} {s u z : IteratorApply.Env} {v : V} {xs : List V}
namespace Getter

def state : Memory :=
  ⟨[{}, {properties := [(key "drop",.accessor (some IteratorStream.identityFn) none false true)]}],
    ⟨.suspendedStart,{}⟩⟩

theorem dynamic : access hooks.call 1 .drop state := by
  apply IteratorApply.read_iff.mpr
  apply Objects.get_iff.mpr
  rfl

theorem no_static : ¬ Ends (slot 1 .drop) state () state := by
  intro ran
  have hit : none = some (.object Method.drop.id : V) := (slot_iff.mp ran).1
  cases hit

end Getter

end JsProof.JSCert.Registered.IteratorInputVM
