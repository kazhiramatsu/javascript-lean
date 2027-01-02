import JModelScopedCallsAndCollections
import FlowOrdinaryDynamicFile
import FlowCallParameterFile
import FlowCallbackOrderFile
import FlowClassStringFactoryFile
import FlowClassStringGateFile
import FlowClassStringHintFile
import FlowResizeSetSourceVerified

/-!
Keep the selection of the dynamic evaluator and the callback's final store.
String conversion uses its own lexer before checking results and the heap.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.JSCert.Registered.Files
open Test262
variable {W Q R : Type} {sys : Flow.System W Q R} {s : W}
  {mode : Bool} {src : String}

theorem dynamic_parameters {m : FunctionAccess.Mode} :
    OrdinaryDynamic.Pass m mode src ↔
      m.includes mode = true ∧
      Accepted sys s OrdinaryDynamic.lex (OrdinaryDynamic.read m) mode src
        (OrdinaryDynamicComposition.Observed mode) := by
  rw [← OrdinaryDynamicComposition.pass_iff,accepted_iff]
  rfl

theorem sloppy_parameter :
    CallParameter.Pass mode src ↔
      mode = false ∧
      Accepted sys s CallParameter.lex CallParameter.parse mode src
        CallParameterComposition.Observed := by
  rw [← CallParameterComposition.pass_iff,accepted_iff]
  rfl

theorem comparator :
    CallbackOrder.Pass mode src ↔
      Accepted sys s CallbackOrder.lex CallbackOrder.parse mode src
        (fun p => ∃ t, AnnexEvalComposition.Trace
          (CallbackOrderComposition.run p) CallbackOrder.base () t) := by
  rw [← CallbackOrderComposition.pass_iff,accepted_iff]
  exact exists_congr fun _ => exists_congr fun _ => by
    simp only [exists_and_left]

theorem string_factory :
    StringFactory.Pass mode src ↔ ∃ a b,
      Accepted sys s (StringLiteralScan.lexCut a b) StringFactory.parse mode src
        StringFactory.FactoryFlow.Complete := by
  rw [← StringFactory.FactoryFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem string_gate :
    StringGate.Pass mode src ↔ ∃ a b,
      Accepted sys s (StringCreationScan.lexCut a b) StringGate.parse mode src
        StringGate.GateFlow.Complete := by
  rw [← StringGate.GateFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem string_hint :
    StringHint.Pass mode src ↔ ∃ a b,
      Accepted sys s (StringCreationScan.lexCut a b) StringHint.parse mode src
        StringHint.HintFlow.Complete := by
  rw [← StringHint.HintFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem resize_set_source :
    TypedRABSetSource.Staged.Pass mode src ↔
      groupedSource sys s TypedRABSetSource.readPiece TypedRABSetSource.grouped mode src
        ResizeSetSource.Passed := by
  rw [grouped_source_iff, ← ResizeSetSource.pass_iff]
  rfl

end JsProof.JSCert.Registered.Files
