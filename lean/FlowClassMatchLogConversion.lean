import FlowClassMatchLogTable

/-! IsRegExp branches on the result of the ordinary @@match read. User methods append an event before evaluating their body. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpMatchOrder.OrderFlow
open Objects
open Values (Text Datum)
open Flow (Runs)
open Flow.Effect (Implements)
open Flow.Linear (machine effect sequence onBlocked resume_effect expectTrue Confirms)
open Flow.Linear.Commands (receipt)
open RegExpCursor.CursorFlow (literalFields record_effect)
open RegExpMatch.AccessFlow (check_effect path path_effect resolves)
open StringScripts (World State proto matchKey)
open StringScripts.StringFlow (Code V OutcomeCode allocate dispatch dispatch_effect fire fires)
open RegExpCoercion.CoerceFlow (native native_iff)
variable {h t : World} {l : Log} {s : Text} {c : Context} {x : Actions}

def probe (c : Context) (x : Actions) : V → OutcomeCode Bool
  | .object i =>
    Flow.ObjectEffect.next (lookup c x i matchKey) fun v =>
      .done (.normal (if v = Objects.Value.undef then (StringFlags.original c.scope i).isSome
        else Objects.Properties.truthy v))
  | _ => .done (.normal false)

theorem probe_iff (c x v) : Implements machine (probe c x v) (fun h => isRegExp c x h v) := by
  cases v with
  | object i =>
    exact Flow.ObjectEffect.chain (lookup_iff c x i matchKey)
      (k := fun v => .done (.normal (if v = Objects.Value.undef then
        (StringFlags.original c.scope i).isSome else Objects.Properties.truthy v)))
      (g := fun v h => some (.normal (if v = Objects.Value.undef then
        (StringFlags.original c.scope i).isSome else Objects.Properties.truthy v),h))
      (fun _ => Implements.done _)
  | _ => exact Implements.done _

def invoke (c : Context) (x : Actions) (fn v : V) : OutcomeCode V :=
  match fn with
  | .object j => .read fun h =>
    if (StringScripts.user h j).isSome then
      (logEntry c.log (label c x v)).bind fun _ => dispatch fn v
    else dispatch fn v
  | _ => .blocked "expected callable object"

theorem invoke_effect (c x fn v args h) :
    effect (invoke c x fn v) h = call c x h fn v args := by
  cases fn with
  | primitive | symbol => rfl
  | object j =>
    dsimp only [invoke,call,effect]
    cases (StringScripts.user h j).isSome with
    | false => exact dispatch_effect _ _ args _
    | true =>
      rw [ite_eq_left rfl,ite_eq_left rfl,sequence,log_effect]
      cases record c.log h (label c x v) with
      | none => rfl
      | some t => exact dispatch_effect _ _ args t

end JsProof.Test262.RegExpMatchOrder.OrderFlow
