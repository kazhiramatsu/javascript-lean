import FlowClassMatchLogPush
import FlowClassRegExpSiteErrorInput
import Test262RegExpMatchOrder

/-! Resolve push through the prototype at each call. Advance the counter only after both array writes. -/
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

def logEntry (l : Log) (s : Text) : Code Unit :=
  (RegExpMatch.AccessFlow.check l.lookup).bind fun _ => .read fun h =>
    (Flow.CallbackPush.store l.id (cursor h) (.primitive (.text s))).bind fun _ =>
      .read fun t => .write (advance t) (.done ())

theorem log_effect (l s h) :
    effect (logEntry l s) h = (record l h s).map receipt := by
  rw [logEntry,(check_effect ..).thenDo,record]
  cases l.lookup.check h with
  | false => rfl
  | true =>
    rw [ite_eq_left rfl,ite_eq_left rfl,effect,sequence,Flow.CallbackPush.effect_push]
    cases h.node l.id with
    | none => rfl
    | some o =>
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      cases Strings.CallbackLog.push o (cursor h) (.primitive (.text s)) <;> rfl

theorem log_iff : Runs machine (logEntry l s) h () t ↔ record l h s = some t :=
  Flow.Linear.Commands.exact_run (log_effect ..)

theorem log_write (ran : Runs machine (logEntry l s) h () t) : Recorded l h s t :=
  recorded (log_iff.mp ran)

def convertible (d : Datum) := literalFields [(Conversion.toStringKey,.method (method d))]

theorem convert_effect (d h) : effect (convertible d) h = convertObject h d := record_effect ..

end JsProof.Test262.RegExpMatchOrder.OrderFlow
