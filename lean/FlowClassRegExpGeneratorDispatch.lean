import FlowClassIteratorExtra
import FlowClassStringLoan
import FlowClassRegExpRequest
import Test262RegExpExecNext

/-! One next call starts at the generator, while exec is
    dynamically dispatched on the captured matcher. Completing a request
    on an exhausted generator never invokes exec again. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpActions.AdvanceFlow
open Objects
open Flow (Runs)
open Flow.Linear (machine effect sequence Confirms expectTrue)
open Flow.ResultAllocation (Padding make exact_iff created_iff)
open RegExpExec (Request Phase)
open StringScripts (State World getter)
open StringScripts.StringFlow (Code V fire fires)
open StringMethodLoan.LoanFlow (resolve resolve_iff)
variable {op : RegExpExec.Ops State} {m : Flow.PatternProtocol.Methods State Empty Empty}
  {i : ObjectId} {q : Request} {phase : Phase} {h t : World} {r : Reply} {pad : Padding}

theorem located {s : StringMethodLoan.Site} {v} :
    StringTrim.locate s h v = some t ↔ StringMethodLoan.Resolved s h v t := by
  refine ⟨StringTrim.located,?_⟩
  intro ok
  have call := StringMethodLoan.LoanFlow.resolved_iff.mpr ok
  rw [Flow.Linear.runs_iff,StringMethodLoan.LoanFlow.lookup_effect] at call
  rw [StringTrim.locate,call]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  simp only [guard,ite_true]
  rfl

def enter (m : Flow.PatternProtocol.Methods State Empty Empty)
    (op : RegExpExec.Ops State) (id : ObjectId) (q : Request) (phase : Phase) :
    Code (Objects.Completion (Option ObjectId)) :=
  (resolve advanceSite (.object id)).bind fun _ =>
    Flow.ReplacementSchedule.request m fire op q phase

theorem enter_iff {out} (ok : Flow.PatternProtocol.Models machine m op)
    (write : Flow.OrdinaryAccess.Dispatches machine fire op.setter) :
    Runs machine (enter m op i q phase) h out t ↔
      ∃ w, StringMethodLoan.Resolved advanceSite h (.object i) w ∧
        RegExpExec.Requested op q w phase (out,t) := by
  rw [enter,Runs.bind_iff]
  exact ⟨fun ⟨_,_,read,hit⟩ => ⟨_,resolve_iff.mp read,
    (Flow.ReplacementSchedule.requested ok write).mp hit⟩,
    fun ⟨_,read,hit⟩ => ⟨(),_,resolve_iff.mpr read,
      (Flow.ReplacementSchedule.requested ok write).mpr hit⟩⟩

theorem completed
    (read : StringMethodLoan.Resolved advanceSite h (.object i) t) :
    Runs machine (enter m op i q .completed) h (.normal none) t :=
  .bind (resolve_iff.mpr read) .done

end JsProof.Test262.RegExpActions.AdvanceFlow
