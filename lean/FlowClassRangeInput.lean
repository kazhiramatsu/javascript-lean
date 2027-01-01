import FlowClassRangeInterrupt
import FlowClassEditStatement
import Test262RangeSplit

/-! The specialized receiver, hook evaluator and error constructor
    all use the same heap as edits and the comparison helper. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RangeScripts.RangeFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine emit)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving changed allowed allow found given)
open Flow.Linear.Commands (receipt)
open SearchEffects

abbrev Code := Flow.Linear.Code Realm

def methods : Flow.RangeSchedule.Methods State Empty Empty where
  edit := EditScripts.EditFlow.methods
  fresh := EditScripts.EditFlow.allocate 0
  overflow := emit rangeError

theorem models : Flow.RangeSchedule.Models machine methods ops := by
  refine ⟨EditScripts.EditFlow.models,?_,?_⟩
  · intro n h x t
    rw [Flow.Linear.runs_iff,methods,EditScripts.EditFlow.allocate_effect]
    rfl
  · intro h x t
    rw [Flow.Linear.runs_iff]
    rfl

def value (i : ObjectId) (k : Key) : Code V :=
  (HookFlow.load i k).bind fun
  | .normal v => .done v
  | _ => .blocked "unexpected property access exception"

theorem value_effect (i k h) : effect (value i k) h = load h i k := by
  rw [value,load]
  apply receiving (HookFlow.load_effect i k h)
  intro v _
  cases v <;> rfl

def input : Input → Code V
  | .basic (.read base property) =>
    (HookFlow.term base).bind fun
    | .object i => .read fun t => fetch (property.eval (project t)) (value i)
    | _ => .blocked "invalid property base"
  | v => HookFlow.input v

theorem input_effect (v h) : effect (input v) h = evalInput h v := by
  have standard (a) := HookFlow.input_effect a h
  cases v with
  | basic b =>
    cases b with
    | read base property =>
      rw [input,evalInput]
      apply receiving (HookFlow.term_effect base h)
      intro a t
      cases a with
      | object i =>
        rw [effect]
        apply Reads.visit
        intro k
        exact value_effect i k t
      | _ => rfl
    | _ => dsimp only [input,evalInput]; exact standard _
  | _ => dsimp only [input,evalInput]; exact standard _

end JsProof.Test262.RangeScripts.RangeFlow
