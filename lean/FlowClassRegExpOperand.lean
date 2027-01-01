import FlowClassRegExpAccess
import FlowClassRegExpExecute
import Test262RegExpOperand

/-! The reads of Math and its properties occur before constructing the
    conversion method. A lastIndex assignment completes before argument
    evaluation inside the following method invocation. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpCursor.CursorFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine emit)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving allowed allow found given)
open Flow.Linear.Commands (receipt)
open Values (Text Datum Number)
open StringScripts (World)
open StringScripts.StringFlow (Code V get get_effect fires fire)
open Flow.Linear (Confirms expectTrue effect_of_implements)
open RegExpMatch.AccessFlow (path path_effect check_effect assign assign_effect assigned)
open RegExpOperand (Operand math pi update Updated)
open StringScripts.StringFlow (operand operand_effect)
open Flow.PatternActions (builtin builtin_iff)
open RegExpSteps (ops)

def evaluate : Operand → Code V
  | .value x => StringCalls.ArgumentFlow.input x
  | .absent => (path (math "NaN" .undef)).bind fun _ => .done .undef
  | .piMethod => (path (math "PI" pi)).bind fun _ =>
      operand (.object [(Conversion.toStringKey,.method ⟨none,.give (.atom (.datum pi))⟩)])

theorem evaluate_effect (x h) : effect (evaluate x) h = x.eval h := by
  cases x with
  | value v => exact StringCalls.ArgumentFlow.input_effect v h
  | absent => rw [evaluate,(path_effect _ _).thenDo]; rfl
  | piMethod =>
    rw [evaluate,(path_effect _ _).thenDo,operand_effect]
    rfl

def prepare (i : ObjectId) : Option Operand → Code Unit
  | none => .done ()
  | some x => (evaluate x).bind (assign i RegExpExec.lastKey)

theorem prepare_effect (i x h) : effect (prepare i x) h = (update h i x).map receipt := by
  cases x with
  | none => rfl
  | some x =>
    rw [prepare,update]
    apply Flow.Linear.Gate.value (evaluate_effect x h)
    intro v t
    exact assign_effect i RegExpExec.lastKey v t

theorem updated_iff {i x h t} : update h i x = some t ↔ Updated h i x t := by
  refine ⟨RegExpOperand.updated,?_⟩
  cases x with
  | none =>
    intro eq
    exact congrArg some eq
  | some x =>
    rintro ⟨v,u,read,write⟩
    rw [update,read]
    exact assigned.mpr write

theorem prepared {i x h t} : Runs machine (prepare i x) h () t ↔ Updated h i x t :=
  (Flow.Linear.Commands.exact_run (prepare_effect ..)).trans updated_iff

end JsProof.Test262.RegExpCursor.CursorFlow
