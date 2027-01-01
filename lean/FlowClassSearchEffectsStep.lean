import FlowClassSearchEffectsCall

/-! Read the expected error from the post-call error table, including
    identity-sensitive matching of errors thrown by the source method. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.SearchEffects.HookFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine emit isolate)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving allowed)
open Flow.Linear.Commands (receipt)
open Objects.ArraySearch (Request Offset)
open Flow.Linear.Gate (allow found)

def command : Statement → Code Unit
  | .bind fresh id e => .read fun h =>
      insist (fresh || (SearchEffects.lookup h id).isSome) <|
      (expression e).bind fun v => .read fun s => .write (bindName s id v) (.done ())
  | .uninitialized id => .read fun h =>
      if (SearchEffects.lookup h id).isSome then .done ()
      else .write (bindName h id .undef) (.done ())
  | .write base key e => (term base).bind fun
    | .object i => .read fun s => fetch (key.eval (project s)) fun k => (expression e).bind (update i k)
    | _ => .blocked "invalid assignment target"
  | .define d => install d
  | .setPrototype name => prototype name
  | .setMethod a k p => method a k p
  | .skip c => (call c).bind fun
    | .normal _ => .done ()
    | _ => .blocked "call threw"
  | .truth e => (expression e).bind fun
    | .primitive (.flag true) => .done ()
    | _ => .blocked "expected true"
  | .same neg a b =>
      (expression a).bind fun x =>
      (expression b).bind fun y => insist (ArrayScripts.same neg x y) (.done ())
  | .throws reason c => (call c).bind fun result =>
      .read fun t => insist (matchesError t reason result) (.done ())

theorem command_effect (s h) : effect (command s) h = (step h s).map receipt := by
  cases s with
  | bind fresh id e =>
    rw [command,effect,step]
    apply allow
    intro _
    apply Flow.Linear.Gate.value (expression_effect e h)
    intros
    rfl
  | uninitialized id =>
    rw [command,effect,step]
    cases (SearchEffects.lookup h id).isSome <;> rfl
  | write base key e =>
    rw [command,step]
    apply Flow.Linear.Gate.value (term_effect base h)
    intro v t
    cases v with
    | object i =>
      rw [effect]
      apply found
      intro k
      apply Flow.Linear.Gate.value (expression_effect e t)
      intro x u
      exact update_effect i k x u
    | _ => rfl
  | same neg a b =>
    rw [command,step]
    apply Flow.Linear.Gate.value (expression_effect a h)
    intro x t
    apply Flow.Linear.Gate.value (expression_effect b t)
    intro y _
    dsimp only
    cases ArrayScripts.same neg x y <;> rfl
  | define d => exact install_effect d h
  | setPrototype id => exact prototype_effect id h
  | setMethod a k p => exact method_effect a k p h
  | truth e =>
    rw [command,step]
    apply Flow.Linear.Gate.value (expression_effect e h)
    intro v _
    cases v with
    | primitive d =>
      cases d with
      | flag b => cases b <;> rfl
      | _ => rfl
    | _ => rfl
  | skip c =>
    rw [command,step]
    apply Flow.Linear.Gate.value (call_effect c h)
    intro result _
    cases result <;> rfl
  | throws reason c =>
    rw [command,step]
    apply Flow.Linear.Gate.value (call_effect c h)
    intro result t
    rw [effect]
    dsimp only
    cases matchesError t reason result <;> rfl

end JsProof.Test262.SearchEffects.HookFlow
