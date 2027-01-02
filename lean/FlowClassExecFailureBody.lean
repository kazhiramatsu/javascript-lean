import FlowClassExecRequest
import FlowClassRegExpSiteCatch
import Test262RegExpExecError

/-! Build an actual array for callback matches. Getter access, string
    conversion, and the lastIndex write occur at different points. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpExecError.ErrorFlow
open Objects
open Values (Text)
open Flow (Runs)
open Flow.Linear (machine effect sequence effect_of_implements)
open RegExpContext.ContextFlow (Plan heapCell)
open RegExpActions (Input Created Handler Installed Resumed operations)
open RegExpActions.ActionFlow (Port Implements Active begin begin_iff enter enter_iff table models)
open RegExpIterator (initial)
open RegExpWord (generatorId)
open StringScripts (State World proto)
open StringScripts.StringFlow (V Code OutcomeCode allocate operand operand_effect fire fires)
open StringIterationError (Observed)
open RegExpMatchError.ErrorFlow (expect expect_iff)
variable {p : Program} {h t u : World} {x : Input} {y : Handler Body}

def array (v : V) : OutcomeCode V :=
  Flow.Linear.fetch (Arrays.literal (some 1) [some v]) fun o =>
    (allocate o).bind fun i => .done (.normal (.object i))

theorem array_effect (v h) : effect (array v) h = result h v := rfl

def body : Port Body := fun b i _ =>
  match b with
  | .raise => StringScripts.StringFlow.raise
  | .primitive d => .done (.normal (.primitive d))
  | .entry =>
    (allocate (proto RegExpIterator.functionPrototype)).bind fun fn =>
    (allocate (proto 0 [(RegExpExec.zeroKey,.accessor (some fn) none true true)])).bind
      fun obj => .done (.normal (.object obj))
  | .conversion => (operand (poison Conversion.toStringKey)).bind array
  | .last text =>
    (operand (poison Conversion.valueOfKey)).bind fun v =>
    (RegExpMatch.AccessFlow.assign i RegExpExec.lastKey v).bind fun _ =>
      array (.primitive (.text text))

theorem implements : Implements body evaluate := by
  intro b i s h
  cases b with
  | raise | primitive | entry => rfl
  | conversion =>
    dsimp only [body,evaluate]
    apply Flow.Linear.Gate.receiving (operand_effect _ h)
    intro v t
    exact array_effect ..
  | last text =>
    dsimp only [body,evaluate]
    apply Flow.Linear.Gate.receiving (operand_effect _ h)
    intro v t
    rw [sequence,RegExpMatch.AccessFlow.assign_effect,RegExpMatchReject.put]
    generalize Objects.set _ _ _ _ _ _ _ = written
    rcases written with _ | ⟨(_|_)|_|_,w⟩ <;> rfl

theorem last_update {text i s out} (ok : Runs machine (body (.last text) i s) h out t) :
    ∃ v a b, Runs machine (operand (poison Conversion.valueOfKey)) h v a ∧
      Objects.Set StringScripts.getter a i RegExpExec.lastKey v (.object i) 3 (.normal true,b) ∧
      Runs machine (array (.primitive (.text text))) b out t := by
  obtain ⟨v,a,first,rest⟩ := Runs.bind_iff.mp ok
  obtain ⟨_,b,written,last⟩ := Runs.bind_iff.mp rest
  exact ⟨v,a,b,first,RegExpMatch.AccessFlow.assigned.mp
    ((Flow.Linear.Commands.exact_run (RegExpMatch.AccessFlow.assign_effect ..)).mp written),last⟩

end JsProof.Test262.RegExpExecError.ErrorFlow
