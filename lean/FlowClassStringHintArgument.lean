import FlowClassStringHintBox

/-! Argument evaluation distinguishes omitted numeric input from undefined and array length construction from element installation. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringHint.HintFlow
open Objects
open Flow.Linear (effect machine insist expectTrue Confirms fetch)
open StringScripts (World State)
open StringScripts.StringFlow (V Code OutcomeCode fire fires)
open StringCoercion (Frame)
open StringCreation (boxes)

def evaluate : Argument → Code V
  | .literal d => .done (.primitive d)
  | .numeric x => fetch (number x) wrapper
  | .boolean x => wrapper (boolean x)
  | .array items => StringCalls.ArgumentFlow.input (.list items)
  | .binding name => .read fun h => fetch (h.extra.read name) .done

theorem evaluate_effect (a h) : effect (evaluate a) h = prepare h a := by
  cases a with
  | literal => rfl
  | numeric x =>
    rw [evaluate,prepare]
    cases number x with
    | none => rfl
    | some n => exact wrapper_effect n h
  | boolean x => exact wrapper_effect (boolean x) h
  | array xs => exact StringCalls.ArgumentFlow.input_effect (.list xs) h
  | binding name =>
    rw [evaluate,prepare,effect]
    cases h.extra.read name <;> rfl

theorem prepared_iff {h a v t} : prepare h a = some (v,t) ↔ Prepared h a v t := by
  refine ⟨prepared,?_⟩
  intro seen
  cases seen with
  | literal => rfl
  | numeric input made => rw [prepare,input]; exact boxed_iff.mpr made
  | boolean made => exact boxed_iff.mpr made
  | array alloc eq =>
    rw [prepare,StringCalls.array,Arrays.construct_iff.mpr alloc]
    exact congrArg some eq
  | binding read => rw [prepare,read]; rfl

theorem evaluate_iff {a h v t} : Flow.Runs machine (evaluate a) h v t ↔ Prepared h a v t := by
  rw [Flow.Linear.runs_iff,evaluate_effect,prepared_iff]

end JsProof.Test262.StringHint.HintFlow
