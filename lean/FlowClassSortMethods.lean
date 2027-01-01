import FlowClassSortAccess
import FlowClassJoinNumber

/-! The comparison environment is fixed by the surrounding script.
    Fresh arrays and deletions use the common range implementation. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.SortScripts.SortFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine emit)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving allowed allow found given)
open Flow.Linear.Commands (receipt)
open Flow.ObjectEffect (next chain)
open Flow.Effect (Implements)
open SearchEffects.HookFlow (term term_effect)
open EditScripts.EditFlow (writeAt write_effect)

def methods (env : Context) : Flow.RangeSchedule.Methods State Empty Empty :=
  {RangeScripts.RangeFlow.methods with
    edit := {EditScripts.EditFlow.methods with
      base := {JoinScripts.JoinFlow.methods with get := load env}
      put := store env}}

theorem models (env print) :
    Flow.RangeSchedule.Models machine (methods env) (ops print env).range := by
  have base := JoinScripts.JoinFlow.models
  have edit := EditScripts.EditFlow.models
  have range := RangeScripts.RangeFlow.models
  refine ⟨⟨⟨base.box,?_,base.has,base.convert⟩,edit.allocate,edit.create,?_,edit.erase⟩,
    range.fresh,range.overflow⟩
  · intro i k h a t
    rw [Flow.Linear.runs_iff,methods,load_effect]
    rfl
  · intro i k v h a t
    rw [Flow.Linear.runs_iff,methods,store_effect]
    rfl

def input (env : Context) : Input → Code V
  | .read base property => (term base).bind fun
    | .object i => .read fun t => fetch (property.eval (SearchEffects.project t)) fun k =>
      (load env i k).bind fun
      | .normal v => .done v
      | _ => .blocked "input getter failed"
    | _ => .blocked "invalid receiver"
  | x => SearchEffects.HookFlow.base.embed (SearchScripts.SearchFlow.input x)

theorem input_effect (env x h) : effect (input env x) h = evalInput env h x := by
  have ordinary (a : Input) := SearchEffects.HookFlow.shared (h := h)
    (SearchScripts.SearchFlow.input_effect a (SearchEffects.project h))
  cases x with
  | read base property =>
    rw [input,evalInput]
    apply receiving (term_effect base h)
    intro value t
    cases value with
    | object i =>
      rw [effect]
      apply Reads.visit
      intro k
      apply receiving (load_effect env i k t)
      intro out _
      cases out <;> rfl
    | _ => rfl
  | _ => dsimp only [input,evalInput]; exact ordinary _

end JsProof.Test262.SortScripts.SortFlow
