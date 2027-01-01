import FlowClassConcatExpression

/-! Property updates, borrowed methods and assertion operands share a
    single heap. Array comparison performs element access on the final heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ConcatScripts.ConcatFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine emit)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving allowed allow found given)
open Flow.Linear.Commands (receipt)
open Flow.ObjectEffect (next chain)
open Flow.Effect (Implements)
open SearchEffects.HookFlow (term term_effect load load_effect)
open SearchEffects (bindName matchesError project)

open RangeScripts.RangeFlow (checkElements elements_effect getter getter_effect discard discard_effect)
open EditScripts.EditFlow (borrow copyMethod borrow_effect copy_effect)
open SearchEffects.HookFlow (update update_effect erase erase_effect)

def compareWith (a b : Expr) (pred : V → V → Bool) : Code Unit :=
  (expression a).bind fun x =>
  (expression b).bind fun y =>
    insist (pred x y) (.done ())

theorem comparison (a b pred h) :
    effect (compareWith a b pred) h = (compare h a b pred).map receipt := by
  rw [compareWith,compare]
  apply Flow.Linear.Gate.value (expression_effect a h)
  intro x t
  apply Flow.Linear.Gate.value (expression_effect b t)
  intro y _
  dsimp only
  cases pred x y <;> rfl

def matchElements (a b : Expr) : Code Unit :=
  (expression a).bind fun
  | .object i => (expression b).bind fun
    | .object j => checkElements i j budget
    | _ => .blocked "invalid comparison target"
  | _ => .blocked "invalid comparison subject"

theorem match_effect (a b h) :
    effect (matchElements a b) h = (observe h a b).map receipt := by
  rw [matchElements,observe]
  apply Flow.Linear.Gate.value (expression_effect a h)
  intro lhs t
  cases lhs with
  | object i =>
    apply Flow.Linear.Gate.value (expression_effect b t)
    intro rhs u
    cases rhs with
    | object j => exact elements_effect i j budget u
    | _ => rfl
  | _ => rfl

def command : Statement → Code Unit
  | .empty id => .read fun h => if (SearchEffects.lookup h id).isSome then .done ()
      else .write (bindName h id .undef) (.done ())
  | .bind b name e => .read fun h => insist (b || (SearchEffects.lookup h name).isSome) <|
      (expression e).bind fun v => .read fun t => .write (bindName t name v) (.done ())
  | .borrow base => (place (.base base)).bind fun i =>
      copyMethod i ArrayScripts.arrayProto key key slot
  | .installTag id => borrow id ArrayScripts.objectProto
      Conversion.toStringKey EditScripts.tagKey ArrayScripts.objectString
  | .write p k arg => (place p).bind fun i =>
      .read fun t => fetch (k.eval (project t)) fun key => (input arg).bind (update i key)
  | .remove p k => (place p).bind fun i =>
      .read fun t => fetch (k.eval (project t)) (erase i)
  | .accessor p k body config => (place p).bind fun i => getter i k body config
  | .skip c => discard (result c)
  | .same neg a b => compareWith a b (ArrayScripts.same neg)
  | .strict a b => compareWith a b ArrayScripts.strict
  | .matches a b => matchElements a b
  | .throws reason c => (call c).bind fun status =>
      .read fun t => insist (matchesError t reason status) (.done ())

theorem command_effect (s h) : effect (command s) h = (step h s).map receipt := by
  cases s with
  | empty id =>
    rw [command,effect,step]
    cases (SearchEffects.lookup h id).isSome <;> rfl
  | bind b name e =>
    rw [command,step,effect]
    apply allow
    intro _
    apply Flow.Linear.Gate.value (expression_effect e h)
    intros
    rfl
  | borrow base =>
    rw [command,step]
    apply Flow.Linear.Gate.value (place_effect (.base base) h)
    intro i t
    exact copy_effect i _ _ _ _ t
  | installTag id => exact borrow_effect id _ _ _ _ h
  | write p k arg =>
    rw [command,step]
    apply Flow.Linear.Gate.value (place_effect p h)
    intro i t
    rw [effect]
    apply found
    intro index
    apply Flow.Linear.Gate.value (input_effect arg t)
    intro x u
    exact update_effect i index x u
  | remove p k =>
    rw [command,step]
    apply Flow.Linear.Gate.value (place_effect p h)
    intro i t
    rw [effect]
    apply found
    intro index
    exact erase_effect i index t
  | accessor p k body config =>
    rw [command,step]
    apply Flow.Linear.Gate.value (place_effect p h)
    exact fun i t => getter_effect i k body config t
  | skip c => exact discard_effect (result_effect c h)
  | same | strict => exact comparison ..
  | «matches» => exact match_effect ..
  | throws reason c =>
    rw [command,step]
    apply Flow.Linear.Gate.value (call_effect c h)
    intro status t
    rw [effect]
    dsimp only
    cases matchesError t reason status <;> rfl

end JsProof.Test262.ConcatScripts.ConcatFlow
