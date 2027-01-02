import FlowTypedWindowCast
import FlowTypedRangeSeries
import FlowTypedSetGateLookup
import Test262TypedWindow

/-! Traverse the concrete constructor roster in harness order, keeping
the mutable-only precondition. A fallback-independent lookup justifies
each selected method before conversion or species creation. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedWindowComposition
open TypedWindow
open Objects.TypedArrays (Element Witness Capacity)
open Objects.TypedArrays.Window (Method Request Span)
open TypedArrayFamily (Family Factory Features)
open TypedSpecies (Input original)
open Objects.DataViews (Bytes)
open Flow.Linear (Code effect machine)
open DataViewFlow (Trace)
open GeneratorMeta (V num)
variable {e : Element} {f : Factory} {w : Witness} {q : Request} {m : Method}
  {a : Input} {env : Setup} {cut : Span} {h t : Memory} {le : Bool} {mem : Bytes}
open TypedArrayStates (Layout)
open TypedArrayFamily (projection)
open TypedRangeComposition (member read sequence_iff)
open TypedCtorNewComposition (executeAt_iff)
open TypedTransferPlans (Direct direct_iff)

def find (e : Element) (method : TypedSpecies.Op) :=
  member method.entry.key method.entry e

def Inherited (l : Layout) (method : TypedSpecies.Op) :=
  let h := projection l.kind .prototype (.named method.entry.key)
  ∀ fallback, Trace (read l.kind method.entry.key fallback) h (.normal (.object method.entry.id)) h

theorem inherited_iff {l : Layout} {method : TypedSpecies.Op} :
    Inherited l method ↔ TypedSpecies.Inherited l method := by
  unfold Inherited TypedSpecies.Inherited
  dsimp only
  apply forall_congr'
  intro fn
  rw [TypedRangeComposition.read,Trace,Flow.VM.execution_iff,Flow.OrdinaryAccess.get_iff (TypedIntrinsic.dispatches fn),Objects.get_iff]

theorem find_iff {l : Layout} {method : TypedSpecies.Op} :
    (Trace (find l.kind method) () () () ∧ Inherited l method) ↔
      TypedSpecies.Inherited l method := by
  refine ⟨fun ok => inherited_iff.mp ok.2,fun ok => ?_⟩
  have all := inherited_iff.mpr ok
  exact ⟨executeAt_iff.mpr (all _),all⟩

def Across (k : Family) (step : Element → Factory → Code Unit Unit)
    (side : Element → Factory → Prop) :=
  ∀ flags : Features, Environment flags → ∀ half,
    Direct (fun f e => step e f) (fun f e => side e f) (k.elements half) flags.factories

theorem across_iff {k : Family} {step : Element → Factory → Code Unit Unit}
    {side goal : Element → Factory → Prop}
    (one : ∀ e f, (Trace (step e f) () () () ∧ side e f) ↔ goal e f) :
    Across k step side ↔ Roster k goal :=
  forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    (direct_iff (ok:=fun f e => goal e f) (fun f e => one e f)).trans sequence_iff.symm

end JsProof.Test262.TypedWindowComposition
