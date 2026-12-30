import ObjectTemporalRejectStringsGrammar

/-!
Check the local calendar date at noon for PlainDate. Check the exact
instant after subtracting any explicit offset for Instant. Ignore
calendar identity for time and instant conversions. Availability checks
use an upper bound so any rejection applies to every host within it.
Possible results remain subject to further validation.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.RejectStrings
open Values (Number Text)
open ISO (Goal Fields Tags State Offset)
open ISO (year two timed)

def calendar (has : Text → Bool) (c : Candidate) (a : Tags) :=
  let k := (a.calendar.getD ISO.isoId).map ISO.lowerASCII
  if c.shortForm then k == ISO.isoId else has k

def within (family : Family) (f : Fields) (a : Tags) : Bool :=
  match family with
  | .instant => f.date.any fun d => f.time.any fun t =>
    decide (f.offset ≠ .absent) && validInstant (d.utc t - f.offset.value)
  | .time => f.time.isSome
  | .date => f.date.any Date.date
  | .dateTime => f.date.any fun d => d.dateTime (f.time.getD {})
  | .yearMonth => f.date.any Date.yearMonth
  | .monthDay => f.date.any fun d =>
    -- An ISO month-day discards the source year before the range test.
    (a.calendar.getD ISO.isoId).map ISO.lowerASCII == ISO.isoId || d.date
  | .zonedDateTime => f.date.isSome && a.zone.isSome
  | .duration => false

def needsCalendar : Family → Bool
  | .instant | .time => false
  | _ => true

def shape (g : Goal) (s : Text) : Option (Candidate × Tags) := do
  let .ok _ := ISO.inspect s | none
  guard (g.allowsZ || !ISO.zulu s)
  let a ← ISO.tags {} .date s
  let c ← read g (s.takeWhile (· != 91))
  return (c,a)

def possible (env : CalendarId.Host) (f : Family) (s : Text) : Bool :=
  match ISO.target f with
  | some g =>
    match shape g s with
    | some (c,a) => within f c.parts a && (!needsCalendar f || calendar env.has c a)
    | none => false
  | none => true

def fails (f : Family) (s : Text) : Bool := !possible CalendarId.all f s

theorem over {env : CalendarId.Host} {c a} (ok : calendar env.has c a = true) :
    calendar CalendarId.all.has c a = true := by
  simp only [calendar] at *
  cases eq : c.shortForm <;> rw [eq] at ok
  · exact env.upper _ ok
  · exact ok

theorem necessary {env : CalendarId.Host} {f s} (h : possible env f s = true) :
    possible CalendarId.all f s = true := by
  unfold possible at *
  split at *
  · split at *
    · simp only [Bool.and_eq_true,Bool.or_eq_true] at *
      exact ⟨h.1,h.2.imp_right over⟩
    · cases h
  · rfl

theorem excluded {f s} (bad : fails f s = true) (env : CalendarId.Host) :
    possible env f s = false := by
  cases ok : possible env f s with
  | false => rfl
  | true => rw [fails,necessary ok] at bad; cases bad

theorem exact_offset {d t off a}
    (h : within .instant ⟨some d,some t,off⟩ a = true) :
    off ≠ .absent ∧ -limit ≤ d.utc t - off.value ∧ d.utc t - off.value ≤ limit := by
  change (decide (off ≠ .absent) && validInstant (d.utc t - off.value)) = true at h
  simpa only [Bool.and_eq_true,decide_eq_true_eq,instant_iff] using h

theorem monthDay_iso (d : Date) (t : Option Time) (off : Offset) :
    within .monthDay ⟨some d,t,off⟩ {} = true := rfl

theorem ignored (env : CalendarId.Host) (s : Text) (f : Family)
    (ok : f = .instant ∨ f = .time) : possible env f s = possible CalendarId.all f s := by
  unfold possible
  split <;> try rfl
  split <;> try rfl
  rcases ok with rfl | rfl <;> rfl

end JsProof.Objects.Temporal.RejectStrings
