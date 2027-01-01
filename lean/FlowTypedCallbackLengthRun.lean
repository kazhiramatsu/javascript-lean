import FlowTypedCallbackFile
import Test262TypedCallbackLength

/-! The input image determines an internal length independently of the
property called length. Derive the bound used by the ordinary scanner
from actual buffer capacity. This also ties the getter counter to the
events of each byte-backed dispatch. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.TypedCallbackLengthComposition
open TypedCallbackLength
open Objects.TypedArrays (Element)
open TypedArrayFamily (Factory Features Visits visits_iff)
open TypedArrayIndex (Prepared)
open TypedCallbackComposition (Visit visit_iff calls_iff supported checked_iff)
variable {p : TypedCallbackLength.Program} {mode le : Bool} {k : Element}

theorem bounded {task : TypedCallback.Program} {f : Factory} {mem : Objects.DataViews.Bytes}
    (ready : Prepared task.sample k f le mem) : task.cells.length ≤ Objects.Arrays.maxLength := by
  have size : task.cells.length * k.bytes * 2 ≤ 65536 := ready.allocated.size
  have width : 0 < k.bytes := by cases k <;> decide
  exact Nat.le_trans (Nat.le_mul_of_pos_right _ width)
    (Nat.le_trans (Nat.le_mul_of_pos_right _ (by decide : 0 < 2)) (Nat.le_trans size (by decide)))

theorem untouched (visit : Visit p.task mode le .passthrough k)
    (c : TypedCallback.Call) (hit : c ∈ p.task.calls) :
    ∃ out, TypedCallback.execute p.task mode c = some out ∧
      ∀ n, getterCount out.events n = n := by
  obtain ⟨mem,init,_,batch⟩ := visit
  have ready := TypedFill.initialized_iff.mp init
  obtain ⟨_,out,dest,checked,_⟩ := calls_iff.mp batch c hit
  have run := (checked_iff.mp checked).1
  have ok := supported ready mode c
  have size := bounded ready
  refine ⟨out,(Flow.Callback.Typed.run_iff ok size).mp run,fun n => ?_⟩
  apply TypedCallbackLength.untouched
  intro event seen
  exact Nat.lt_of_lt_of_le (TypedCallback.physical ready
    ((Flow.Callback.Typed.trace_iff ok).mp run) seen).1 size

theorem completed_iff :
    Visit p.task mode le .passthrough k ↔ Completed p mode k le := by
  constructor
  · intro visit
    obtain ⟨first,second⟩ := chain k p.setup
    exact ⟨second,⟨_,first⟩,installation _ _ _,visit_iff.mp visit,untouched visit⟩
  · exact fun ok => visit_iff.mpr ok.execute

end JsProof.Test262.TypedCallbackLengthComposition
