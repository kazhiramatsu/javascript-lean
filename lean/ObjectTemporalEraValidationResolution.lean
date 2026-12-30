import ObjectTemporalEraValidationRequests

/-!
Compute the calendar day before adding the actual UTC time.
For PlainMonthDay, retain only the resolved month code and day
when the reference date is selected in the complete ISO interval.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.EraValidation
open Values (Number Text)
open Civil MonthReference

def code (v : DateValue) := v.calendarYear.code v.place.month

def monthDay (s : Civil.System) (v : DateValue) : Option Payload := do
  let xs ← periods s
  let ref ← MonthReference.date xs (code v) v.place.day
  return .monthDay ref

def store (q : Request) (v : DateValue) : Option Payload :=
  let d := v.place.date v.calendarYear
  match q.family with
  | .date => some (.date d)
  | .dateTime => some (.dateTime d q.clock)
  | .yearMonth => some (.yearMonth d)
  | .monthDay => monthDay q.system v
  | .zonedDateTime => some (.zonedUTC (d.utc q.clock))
  | _ => none

def evaluate (q : Request) : Option Payload := do
  let v ← createDate q.system q.kind q.input
  let x ← store q v
  guard (x.valid && decide (x.family = q.family))
  return x

inductive Stored (q : Request) (v : DateValue) : Payload → Prop where
  | date : q.family = .date → Stored q v (.date (v.place.date v.calendarYear))
  | dateTime : q.family = .dateTime → Stored q v (.dateTime (v.place.date v.calendarYear) q.clock)
  | yearMonth : q.family = .yearMonth → Stored q v (.yearMonth (v.place.date v.calendarYear))
  | monthDay {xs : List Period} {ref : Date} : q.family = .monthDay →
    Chosen q.system xs (code v) v.place.day ref → Stored q v (.monthDay ref)
  | zoned : q.family = .zonedDateTime →
    Stored q v (.zonedUTC ((v.place.date v.calendarYear).utc q.clock))

variable {q : Request} {v : DateValue} {x : Payload}

theorem unpack {a : Option α} {f : α → Option β} {b : β}
    (h : (a >>= f) = some b) : ∃ x, a = some x ∧ f x = some b := by
  cases a with
  | none => cases h
  | some x => exact ⟨x,rfl,h⟩

theorem selected (family : q.family = .monthDay) (ok : monthDay q.system v = some x) :
    Stored q v x := by
  unfold monthDay at ok
  obtain ⟨xs,span,ok⟩ := unpack ok
  obtain ⟨d,hit,eq⟩ := unpack ok
  cases eq
  exact .monthDay family (chosen (complete span) hit)

theorem stored (ok : store q v = some x) : Stored q v x := by
  unfold store at ok
  dsimp only at ok
  cases family : q.family <;> rw [family] at ok
  case monthDay => exact selected family ok
  all_goals cases ok
  · exact .date family
  · exact .dateTime family
  · exact .yearMonth family
  · exact .zoned family

end JsProof.Objects.Temporal.EraValidation
