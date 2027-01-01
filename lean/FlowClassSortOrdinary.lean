import FlowClassSortExpression

/-! The heap-only instructions run with a fixed closure table.
    Array length assignment requires an actual Number in this fragment. -/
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

def setup (base : Term) : Code ObjectId :=
  (term base).bind fun
  | .object i => .done i
  | _ => .blocked "expected a setup object"

theorem setup_effect (base h) : effect (setup base) h = invokeSetup h base := by
  rw [setup,invokeSetup]
  apply receiving (term_effect base h)
  intro v _
  cases v <;> rfl

def ordinary (env : Context) : Statement → Code Unit
  | .comparator .. | .accessor .. => .blocked "closure declaration"
  | .write base property value =>
    (setup base).bind fun i => .read fun t => fetch (property.eval (SearchEffects.project t)) fun k =>
      (input env value).bind fun v => .read fun u =>
        if k = Assign.lengthKey ∧ ArrayScripts.isArray (SearchEffects.project u) i then
          insist (numberValue v) (putData i k v)
        else putData i k v
  | .borrow base m => (setup base).bind fun i =>
    EditScripts.EditFlow.copyMethod i ArrayScripts.arrayProto (key m) (key m) (slot m)
  | .remove base property => (setup base).bind fun i => .read fun t =>
      fetch (property.eval (SearchEffects.project t)) (SearchEffects.HookFlow.erase i)
  | .bind kind id expr => .read fun h => insist (kind.allowed h id) <|
      (expression env expr).bind fun v => .read fun t =>
        .write (SearchEffects.bindName t id v) (.done ())
  | .skip c => (result env c).bind fun _ => .done ()
  | .same neg a b => compareWith env a b (ArrayScripts.same neg)
  | .strict a b => compareWith env a b ArrayScripts.strict
  | .matches a b => observe env a b
  | .truth expr => (expression env expr).bind fun
      | .primitive (.flag true) => .done ()
      | _ => .blocked "expected true"
  | .throws expected c => (call env c).bind fun out => .read fun t =>
      insist (SearchEffects.matchesError t expected out) (.done ())

theorem ordinary_effect (env s h) :
    effect (ordinary env s) h = (ordinaryStep env h s).map receipt := by
  cases s with
  | comparator | accessor => rfl
  | write base property value =>
    rw [ordinary,ordinaryStep]
    apply Flow.Linear.Gate.value (setup_effect base h)
    intro i t
    rw [effect]
    apply found
    intro k
    apply Flow.Linear.Gate.value (input_effect env value t)
    intro v u
    rw [effect]
    dsimp only
    by_cases isLength : k = Assign.lengthKey ∧ ArrayScripts.isArray (SearchEffects.project u) i
    · rw [ite_eq_left isLength,ite_eq_left isLength]
      exact allow fun _ => wrote i k v u
    rw [ite_eq_right isLength,ite_eq_right isLength]
    exact wrote i k v u
  | borrow base m =>
    rw [ordinary,ordinaryStep]
    apply Flow.Linear.Gate.value (setup_effect base h)
    intro i t
    exact EditScripts.EditFlow.copy_effect i _ _ _ _ t
  | remove base property =>
    rw [ordinary,ordinaryStep]
    apply Flow.Linear.Gate.value (setup_effect base h)
    intro i t
    rw [effect]
    exact found fun k => SearchEffects.HookFlow.erase_effect i k t
  | bind kind id expr =>
    rw [ordinary,effect,ordinaryStep]
    apply allow
    intro _
    apply Flow.Linear.Gate.value (expression_effect env expr h)
    intros
    rfl
  | skip c =>
    rw [ordinary,sequence,result_effect,ordinaryStep]
    cases normal env h c <;> rfl
  | same => exact compared _ _ _ _ _
  | strict => exact compared _ _ _ _ _
  | «matches» => exact observed _ _ _ _
  | truth expr =>
    rw [ordinary,ordinaryStep]
    apply Flow.Linear.Gate.value (expression_effect env expr h)
    intro v _
    cases v with
    | primitive d =>
      cases d with
      | flag b => cases b <;> rfl
      | _ => rfl
    | _ => rfl
  | throws expected c =>
    rw [ordinary,ordinaryStep]
    apply Flow.Linear.Gate.value (call_effect env c h)
    intro out t
    rw [effect]
    dsimp only
    cases SearchEffects.matchesError t expected out <;> rfl

end JsProof.Test262.SortScripts.SortFlow
