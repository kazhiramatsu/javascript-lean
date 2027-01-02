import FlowTypedCtorPopNext
import FlowClassOrdinarySet

/-! The shared prototype is updated with ordinary Set. The later
iterator and the original array both use inherited methods. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCtorPopComposition
open TypedCtorPop
open TypedCtorObject (Memory answer)
open TypedStaticGate.Id (src iter openIt)
open TypedIntrinsic (dispatch dispatches)
open Flow.Linear (Code machine expansion effect sequence fetch)
open Flow (Runs)
open GeneratorMeta (V)
variable {h t : Memory} {v : V} {p : TypedCtorPop.Program}
open GeneratorMeta (key)
open TypedStaticGate (iteratorKey)
open TypedStaticGate.Id (arrayProto)
open Objects.Keyed.Constructor (nextKey)
open Objects.TypedArrays.Species (number)
open TypedIntrinsic (Read trace_iff)

def Installed (p : TypedCtorPop.Program) :=
  ArrayIterator.Created .bare ∧
  (∀ call, Read call (before p) emptyId (key "values") 2 (.normal (.object openIt)) (before p)) ∧
  (∀ r, Objects.Lineage.objectGet r (before p) (.object probe) =
    some (.normal (.object holder),before p)) ∧
  (∀ call, Flow.VM.Trace expansion
    (Flow.VM.start (Flow.OrdinaryAccess.set (dispatch call) holder nextKey
      (.object replacement) (.object holder) 1) (before p))
    (Flow.VM.start (.done (.normal true)) (initial p))) ∧
  (∀ call, Read call (initial p) src iteratorKey 2 (.normal (.object openIt)) (initial p)) ∧
  (∀ call, Read call (initial p) iter nextKey 2 (.normal (.object replacement)) (initial p)) ∧
  Objects.Arrays.literal (some arrayProto) (p.values.map fun x => some (number x)) =
    some (arrayObj p.values)

theorem installed_iff : Installed p ↔ TypedCtorPop.Installed p := by
  constructor
  · rintro ⟨fresh,openEmpty,parent,update,method,next,array⟩
    refine ⟨fresh,fun c => trace_iff.mp (openEmpty c),parent,?_,
      fun c => trace_iff.mp (method c),fun c => trace_iff.mp (next c),array⟩
    intro c
    exact Objects.set_iff.mpr ((Flow.OrdinaryAccess.set_iff (dispatches c) _ _ _ _ _).mp
      (Flow.VM.execution_iff.mp (update c)))
  · intro seen
    refine ⟨seen.creation,fun c => trace_iff.mpr (seen.empty c),seen.parent,?_,
      fun c => trace_iff.mpr (seen.method c),fun c => trace_iff.mpr (seen.inherited c),seen.array⟩
    intro c
    exact Flow.VM.execution_iff.mpr ((Flow.OrdinaryAccess.set_iff (dispatches c) _ _ _ _ _).mpr
      (Objects.set_iff.mp (seen.installed c)))

end JsProof.Test262.TypedCtorPopComposition
