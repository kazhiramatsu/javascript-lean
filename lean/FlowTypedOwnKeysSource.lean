import FlowTypedOwnKeysList
import FlowTypedArrayConcreteCreate
import FlowTypedWindowObserve
import FlowTypedCallbackInit

/-! A direct instance, an initialized factory view and a sharing
subarray each yield a concrete witness. No key expectation is used
while preparing or slicing the source. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedOwnKeysComposition
open TypedOwnKeys
open Objects.TypedArrays (Witness Element)
open TypedArrayFamily (Factory Family)
open DataViewFlow (Trace)
open Flow.Linear (Code machine)
variable {w : Witness} {e : Element} {f : Factory} {s : Style}
  {family : Family} {le : Bool} {p : TypedOwnKeys.Program}
open TypedSpecies (Input original)
open TypedWindow (output)
open TypedWindowComposition (select Phases phases_iff)
open TypedFill (Initialized initialized_iff)
open TypedArrayConcreteComposition (create create_iff)
variable {src : Source}

def allocate (e : Element) := create (fun _ _ _ h => (.typeError,h)) e 0

def Empty (e : Element) :=
  let h := TypedArrayInstances.initial
  Trace (allocate e) h () (h.withArray e 0)

theorem empty_iff : Empty e ↔ TypedArrayInstances.Created e 0 TypedArrayInstances.initial :=
  Flow.VM.execution_iff.trans (create_iff.trans (and_iff_left rfl))

inductive Produced (family : Family) (e : Element) (f : Factory) (le : Bool) :
    Source → Witness → Prop where
  | empty (ok : Empty e) : Produced family e f le .empty (emptyView e)
  | direct {xs mem} (prep : Initialized (Input.mk family xs).sample e f le mem) :
      Produced family e f le (.factory xs none) (original ⟨family,xs⟩ e f)
  | region {xs mem i cut events}
      (prep : Initialized (Input.mk family xs).sample e f le mem)
      (lookup : Trace (select e (part xs i)) () () ())
      (sub : Phases ⟨family,xs⟩ .absent e f le mem (part xs i) cut events) :
      Produced family e f le (.factory xs (some i))
        (output (original ⟨family,xs⟩ e f) cut .subarray)

theorem produced_iff : Produced family e f le src w ↔ Made family e f le src w := by
  constructor
  · intro run
    cases run with
    | empty ok => exact .empty (empty_iff.mp ok)
    | direct prep => exact .direct (initialized_iff.mp prep)
    | region prep get sub => exact .region (initialized_iff.mp prep) (phases_iff.mp ⟨get,sub⟩)
  · intro made
    cases made with
    | empty ok => exact .empty (empty_iff.mpr ok)
    | direct prep => exact .direct (initialized_iff.mpr prep)
    | region prep sub =>
      obtain ⟨get,run⟩ := phases_iff.mpr sub
      exact .region (initialized_iff.mpr prep) get run

end JsProof.Test262.TypedOwnKeysComposition
