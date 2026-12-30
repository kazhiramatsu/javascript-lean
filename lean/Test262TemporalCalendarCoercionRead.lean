import Test262TemporalStringOptionLoop
import Test262TemporalStringOptionRead
import Test262TemporalCalendarRenderRead
import Test262TemporalCalendarRenderCreate

/-!
Read an explicit Gregorian constructor and both callbacks. Use one observer reply for the option read and for computing the printed calendar annotation.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalCalendarCoercion
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.CoerceOption (Sample negatives)
open Objects.Temporal.CalendarRender (Name Show Intl display)
open TemporalTypes (Global TypeErrorInfo)
open TemporalInvalid (Realm Site)
open TemporalRound (Point)
open TemporalCalendarRender (attach)
open TemporalStringOption (Clear Walk Bound Entry)
open Objects.Temporal.Options (ascii)
variable {S : Type} {r : Realm} {e : TypeErrorInfo} {h : CalendarId.Host}
  {w t z : World S} {i : ObjectId} {c : TemporalCalendarRender.Slots} {v : Payload} {strict : Bool}

structure Program where
  family : Family
  left : List Literal
  receiver : String
  reply : Text
  expected : Text
  deriving Lean.ToExpr

def Program.render (p : Program) : TemporalCalendarRender.Program :=
  ⟨p.family,p.left,p.receiver,.showName (some p.reply),⟨.gregorian,p.expected,none⟩,none⟩

def Program.method (p : Program) : TemporalStringOption.Program :=
  ⟨⟨p.family,p.left ++ [.text Name.gregorian.id]⟩,.display p.expected,
    ⟨.calendarName,none⟩,p.reply⟩

abbrev Tokens := TemporalLex.Tokens
abbrev lexAll := TemporalStringOption.lexAll

open TemporalLex (take word string arrow family)
def parse (ts : Tokens) : Option Program := do
  let (id,t) ← word (← take [.word "const"] ts)
  guard (["date","datetime","monthday","yearmonth"].contains id)
  let (f,t) ← family (← take [.eq,.word "new"] t)
  let (l,t) ← TemporalCalendarRender.args false [] 11 (← take [.lp] t)
  let (reply,t) ← string (← take [.semi,.word "TemporalHelpers",.dot,.word "checkStringOptionWrongType",
    .lp,.str (ascii "calendarName"),.comma] t)
  let t ← arrow (← take [.comma,.lp,.word "calendarName",.rp] t)
  let t ← arrow (← take [.word id,.dot,.word "toString",.lp,.lc,.word "calendarName",
    .rc,.rp,.comma,.lp,.word "result",.comma,.word "descr",.rp] t)
  let (out,t) ← string (← take [.word "assert",.dot,.word "sameValue",.lp,.word "result",.comma] t)
  let [] ← take [.comma,.word "descr",.rp,.comma,.rp,.semi] t | none
  return ⟨f,l,id,reply,out⟩

def check (p : Program) :=
  TemporalCalendarRender.check p.render &&
    p.method.plan.valid p.family p.method.bag p.reply && Strings.allowed p.expected &&
    decide (p.render.plan.mode p.family = CalendarRender.option (some p.reply))

structure Checked (p : Program) (v : Payload) (s : Show) : Prop where
  render : TemporalCalendarRender.Checked p.render v s
  option : CoerceOption.Valid p.method.plan p.family p.method.bag p.reply
  choice : CalendarRender.option (some p.reply) = some s
  exactText : Strings.allowed p.expected = true

theorem checked {p : Program} (ok : check p = true) : ∃ v s, Checked p v s := by
  obtain ⟨h,agree⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨both,valid⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨first,second⟩ := Bool.and_eq_true_iff.mp both
  obtain ⟨_,_,proof⟩ := TemporalCalendarRender.checked first
  exact ⟨_,_,proof,CoerceOption.valid second,(of_decide_eq_true agree).symm.trans proof.mode,valid⟩

end JsProof.Test262.TemporalCalendarCoercion
