import FlowClassRangeWrite

/-! Setup statements and ordinary edit plans share the callback
    machine. A caught result is checked on the heap at interruption. -/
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
open Flow.Callback.Profile.LinearStore (wrap performs)
open EditScripts.EditFlow (driver borrow copyMethod borrow_effect copy_effect)

def command : Statement → CallbackComposition.Program Unit
  | .setup s => CallbackComposition.statement [] s
  | .write base k arg => wrap (write base k arg)
  | .borrow id m => wrap (borrow id ArrayScripts.arrayProto (key m) (key m) (slot m))
  | .borrowObject m => wrap (copyMethod ArrayScripts.objectProto ArrayScripts.arrayProto
      (key m) (key m) (slot m))
  | .install arg k body cfg => wrap (discard (expression (.defined arg k body cfg)))
  | .remove base k => wrap (erase base k)
  | .bind b name e => wrap <| .read fun h => insist (b.allowed h name) <|
      (expression e).bind fun v => .read fun t => .write (bindName t name v) (.done ())
  | .skip c => wrap (discard (result c))
  | .same neg a b => wrap (compareWith a b (ArrayScripts.same neg))
  | .strict a b => wrap (compareWith a b ArrayScripts.strict)
  | .matches a b => wrap (matchElements a b)
  | .truth e => wrap <| (expression e).bind fun
    | .primitive (.flag true) => .done ()
    | _ => .blocked "expected true"
  | .throws reason c => wrap <| (call c).bind fun status =>
      .read fun t => insist (matchesError t reason status) (.done ())

theorem command_exact (s h) :
    Flow.Callback.Profile.Performs driver h (command s) (step h s) := by
  cases s with
  | setup x => exact CallbackComposition.exact_step x
  | write => exact performs (write_effect ..)
  | borrow => exact performs (borrow_effect ..)
  | borrowObject => exact performs (copy_effect ..)
  | install arg k body cfg =>
    exact performs (discard_effect (expression_effect (.defined arg k body cfg) h))
  | remove => exact performs (erase_effect ..)
  | bind b name e =>
    rw [command,step]
    apply performs
    rw [effect]
    apply allow
    intro _
    apply Flow.Linear.Gate.value (expression_effect e h)
    intros
    rfl
  | skip c => exact performs (discard_effect (result_effect c h))
  | same | strict => exact performs (comparison ..)
  | «matches» => exact performs (match_effect ..)
  | truth e =>
    rw [command,step]
    apply performs
    apply Flow.Linear.Gate.value (expression_effect e h)
    intro v t
    cases v with
    | primitive d =>
      cases d with
      | flag b => cases b <;> rfl
      | _ => rfl
    | _ => rfl
  | throws reason c =>
    rw [command,step]
    apply performs
    apply Flow.Linear.Gate.value (call_effect c h)
    intro status t
    rw [effect]
    dsimp only
    cases matchesError t reason status <;> rfl

end JsProof.Test262.RangeScripts.RangeFlow
