import JModelFiles
import FlowTypedCallbackGateRun
import FlowTypedCallbackCountFile
import FlowTypedSearchFile
import FlowTypedCallbackChangeFile
import FlowTypedCallbackDetach
import FlowTypedCallbackPredicate
import FlowTypedSearchNaNFile

/-!
Typed searches remember when the buffer was detached and what was
written to it. Callback traces record each visit and short circuit.
NaN queries quantify over representations and byte orders.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.JSCert.Registered.Files
open Test262
variable {W Q R : Type} {sys : Flow.System W Q R} {s : W}
  {mode : Bool} {src : String}

theorem typed_callback_gate :
    TypedCallbackGate.Pass mode src ↔
      Accepted sys s TypedCallbackGate.lexAll TypedCallbackGate.parse mode src
        TypedCallbackGateComposition.Passed := by
  rw [accepted_iff, ← TypedCallbackGateComposition.pass_iff]
  rfl

theorem typed_callback_count :
    TypedCallbackCount.Pass mode src ↔
      Accepted sys s TypedCallbackCount.lexAll TypedCallbackCount.parse mode src
        TypedCallbackCountComposition.Passed := by
  rw [accepted_iff, ← TypedCallbackCountComposition.pass_iff]
  rfl

theorem typed_search :
    TypedSearch.Pass mode src ↔
      Accepted sys s TypedSearch.lexAll TypedSearch.parse mode src
        (TypedSearchComposition.File false) := by
  rw [accepted_iff, ← TypedSearchComposition.pass_iff]
  rfl

theorem typed_search_detach :
    TypedSearchDetach.Pass mode src ↔
      Accepted sys s TypedSearch.lexAll TypedSearch.parse mode src
        (TypedSearchComposition.File true) := by
  rw [accepted_iff, ← TypedSearchComposition.detach_iff]
  rfl

theorem typed_callback_change :
    TypedCallbackChange.Pass mode src ↔
      Accepted sys s TypedCallbackChange.lexAll TypedCallbackChange.parse mode src
        TypedCallbackChangeComposition.Passed := by
  rw [accepted_iff, ← TypedCallbackChangeComposition.pass_iff]
  rfl

theorem typed_callback_detach :
    TypedCallbackDetach.Pass mode src ↔
      Accepted sys s TypedCallbackDetach.lexAll TypedCallbackDetach.parse mode src
        TypedCallbackDetachComposition.Passed := by
  rw [accepted_iff, ← TypedCallbackDetachComposition.pass_iff]
  rfl

theorem typed_callback_predicate :
    TypedCallbackPredicate.Pass mode src ↔
      Accepted sys s TypedCallbackPredicate.lexAll TypedCallbackPredicate.parse mode src
        TypedCallbackPredicateComposition.Passed := by
  rw [accepted_iff, ← TypedCallbackPredicateComposition.pass_iff]
  rfl

theorem typed_search_nan :
    TypedSearchNaN.Pass mode src ↔
      Accepted sys s TypedSearchNaN.lexAll TypedSearchNaN.parse mode src
        TypedSearchNaNComposition.File := by
  rw [accepted_iff, ← TypedSearchNaNComposition.pass_iff]
  rfl

end JsProof.JSCert.Registered.Files
