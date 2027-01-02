import JModelArrayJoinExpression
import FlowClassConcatStatement

/-! Reuse the ordinary update, deletion and getter programs. An
expected exception is inspected on the heap left by that invocation. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ArrayJoinVM
open Objects Test262
open Flow (Runs)
open Flow.Linear (machine effect fetch sequence effect_of_implements)
open Flow.Linear.Gate (receiving)
open Flow.Linear.Query (Reads)
open Flow.ObjectEffect (next chain)
open Test262.JoinScripts (Realm V Printer Render Method)
open Test262.JoinScripts.JoinFlow (Code ResultCode)
open Values (Text)
variable {h t u : Realm} {i : ObjectId}

open Test262.JoinScripts (Statement step)
open Test262.RangeScripts.RangeFlow (getter getter_effect discard discard_effect)
open Test262.EditScripts.EditFlow (copyMethod copy_effect)
open Test262.SearchEffects.HookFlow (update update_effect erase erase_effect)
open Test262.SearchEffects (bindName matchesError project)
open Test262.ConcatScripts.ConcatFlow (place place_effect)
open Flow.Linear (insist)
open Flow.Linear.Gate (allow found)
open Flow.Linear.Commands (receipt)

def command : Statement → Code Unit
  | .bind fresh name e => .read fun h =>
      insist (fresh || (SearchEffects.lookup h name).isSome) <|
        (expr e).bind fun x => .read fun t => .write (bindName t name x) (.done ())
  | .borrow base m => (place (.base base)).bind fun i =>
      copyMethod i ArrayScripts.arrayProto m.key m.key m.slot
  | .write base k arg => (place (.base base)).bind fun i =>
      .read fun t => fetch (k.eval (project t)) fun key => (input arg).bind (update i key)
  | .remove base k => (place (.base base)).bind fun i =>
      .read fun t => fetch (k.eval (project t)) (erase i)
  | .accessor base k body config => (place (.base base)).bind fun i => getter i k body config
  | .skip c => discard (result c)
  | .same neg a b => compare a b (ArrayScripts.same neg)
  | .strict a b => compare a b ArrayScripts.strict
  | .throws reason c => (call c).bind fun tag =>
      .read fun t => insist (matchesError t reason tag) (.done ())

theorem command_effect (s h) : effect (command s) h = (JoinScripts.step h s).map receipt := by
  cases s with
  | bind fresh name e =>
    rw [command,step,effect]
    apply allow
    intro _
    apply Flow.Linear.Gate.value (expr_effect e h)
    intros
    rfl
  | borrow base m =>
    rw [command,step]
    apply Flow.Linear.Gate.value (place_effect (.base base) h)
    intro i t
    exact copy_effect i _ _ _ _ t
  | write base k arg =>
    rw [command,step]
    apply Flow.Linear.Gate.value (place_effect (.base base) h)
    intro i t
    rw [effect]
    apply found
    intro index
    apply Flow.Linear.Gate.value (input_effect arg t)
    intro x u
    exact update_effect i index x u
  | remove base k =>
    rw [command,step]
    apply Flow.Linear.Gate.value (place_effect (.base base) h)
    intro i t
    rw [effect]
    apply found
    intro index
    exact erase_effect i index t
  | accessor base k body config =>
    rw [command,step]
    apply Flow.Linear.Gate.value (place_effect (.base base) h)
    exact fun i t => getter_effect i k body config t
  | skip c => exact discard_effect (result_effect c h)
  | same | strict => exact comparison ..
  | throws reason c =>
    rw [command,step]
    apply Flow.Linear.Gate.value (call_effect c h)
    intro tag t
    rw [effect]
    dsimp only
    cases matchesError t reason tag <;> rfl

theorem statement {s : Statement} :
    Runs machine (command s) h () t ↔ JoinScripts.Performs h s t := by
  rw [Flow.Linear.runs_iff,command_effect,← JoinScripts.step_iff]
  cases step h s <;> constructor <;> intro e <;> cases e <;> rfl

end JsProof.JSCert.Registered.ArrayJoinVM
