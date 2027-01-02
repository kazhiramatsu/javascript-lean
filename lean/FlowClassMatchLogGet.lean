import FlowClassMatchLogEntry

/-! A failed flags-object conversion keeps the log append. A failure in the append itself uses the earlier heap. -/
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

def matchRead (c : Context) (x : Actions) : OutcomeCode V :=
  onBlocked ((logEntry c.log x.matchLabel).bind fun _ =>
    .done (.normal (.primitive (.flag x.matching)))) (.done .typeError)

theorem match_effect (c x h) : effect (matchRead c x) h = some (matching c x h) := by
  rw [matchRead,onBlocked,effect,resume_effect,sequence,log_effect,matching]
  cases record c.log h x.matchLabel <;> rfl

def textResult (s : Text) : OutcomeCode V :=
  onBlocked ((convertible (.text s)).bind fun j => .done (.normal (.object j))) (.done .typeError)

theorem text_effect (s h) : effect (textResult s) h = some
    (match convertObject h (.text s) with
    | none => (.typeError,h)
    | some (j,t) => (.normal (.object j),t)) := by
  rw [textResult,onBlocked,effect,resume_effect,sequence,convert_effect]
  cases convertObject h (.text s) with
  | none => rfl
  | some pair => cases pair;rfl

def flagsRead (c : Context) (x : Actions) : OutcomeCode V :=
  onBlocked ((logEntry c.log x.flagsLabel).bind fun _ => textResult x.flags) (.done .typeError)

theorem flags_effect (c x h) : effect (flagsRead c x) h = some (flags c x h) := by
  rw [flagsRead,onBlocked,effect,resume_effect,sequence,log_effect,flags]
  cases record c.log h x.flagsLabel with
  | none => rfl
  | some t =>
    dsimp only [Option.map_some,receipt,Option.bind_eq_bind,Option.bind_some]
    rw [text_effect]
    rfl

end JsProof.Test262.RegExpMatchOrder.OrderFlow
