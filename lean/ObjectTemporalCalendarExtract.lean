import ObjectTemporalCalendarWitness

/-!
Recognize the mandatory calendar in a bare identifier or a supported
date, month-day, year-month, or UTC zoned date-time. Successful dates need the complete
field parser as well as the shared annotation guards. Unknown calendars
and other shapes deliberately produce no positive certificate.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 23000
namespace JsProof.Objects.Temporal
open Values (Text)
namespace CalendarId
open ISO (isoId lowerASCII)

def fromDate (src : Text) (f : Family) : Bool :=
  (ISO.convert f src).isSome &&
    match ISO.tags {} .date src with
    | some a => (a.zone.isNone || decide (f = .zonedDateTime)) && decide ((a.calendar.getD isoId).map lowerASCII = isoId)
    | none => false

def extracted (src : Text) :=
  if plausible src then fromDate src .dateTime || fromDate src .monthDay || fromDate src .yearMonth || fromDate src .zonedDateTime
  else ISO.valueOK src && decide (src.map lowerASCII = isoId)

inductive Recognized (src : Text) : Prop where
  | bare : plausible src = false → ISO.valueOK src = true →
      src.map lowerASCII = isoId → Recognized src
  | calendar {a f v} : plausible src = true →
      (f = .dateTime ∨ f = .monthDay ∨ f = .yearMonth ∨ f = .zonedDateTime) →
      ISO.Parsed f src v → ISO.tags {} .date src = some a → (a.zone = none ∨ f = .zonedDateTime) →
      (a.calendar.getD isoId).map lowerASCII = isoId → Recognized src

variable {src : Text}

theorem dated {f} (pre : plausible src = true)
    (kind : f = Family.dateTime ∨ f = .monthDay ∨ f = .yearMonth ∨ f = .zonedDateTime)
    (ok : fromDate src f = true) : Recognized src := by
  rw [fromDate,Bool.and_eq_true] at ok
  obtain ⟨found,read⟩ := ok
  cases hit : ISO.convert f src with
  | none => rw [hit] at found; cases found
  | some v =>
    cases tag : ISO.tags {} .date src with
    | none => rw [tag] at read; cases read
    | some a =>
      rw [tag] at read
      change ((a.zone.isNone || decide (f = .zonedDateTime)) && decide ((a.calendar.getD isoId).map lowerASCII = isoId)) = true at read
      rw [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,decide_eq_true_eq] at read
      exact .calendar pre kind (ISO.parsed hit) tag (read.1.imp_left Option.isNone_iff_eq_none.mp) read.2

theorem recognized (ok : extracted src = true) : Recognized src := by
  unfold extracted at ok
  split at ok
  next pre =>
    rw [Bool.or_eq_true,Bool.or_eq_true,Bool.or_eq_true] at ok
    rcases ok with ((one | two) | three) | zoned
    · exact dated pre (.inl rfl) one
    · exact dated pre (.inr (.inl rfl)) two
    · exact dated pre (.inr (.inr (.inl rfl))) three
    · exact dated pre (.inr (.inr (.inr rfl))) zoned
  next pre =>
    rw [Bool.and_eq_true,decide_eq_true_eq] at ok
    exact .bare (Bool.eq_false_iff.mpr pre) ok.1 ok.2

theorem Recognized.canonical (ok : Recognized src) :
    ∃ id, Source true src id ∧ id.map lowerASCII = isoId := by
  cases ok with
  | bare _ value same => exact ⟨_,.bare rfl value,same⟩
  | calendar start _ parsed tags _ same =>
    obtain ⟨_,_,_,_,_,inspected,_⟩ := parsed.input
    obtain ⟨ns,possible⟩ := ISO.inspected (ISO.common inspected)
    exact ⟨_,.parsed ⟨start,ns,_,possible⟩ tags,same⟩

theorem Recognized.accepts (ok : Recognized src) (env : Host) : Accepts env true src := by
  obtain ⟨id,source,same⟩ := ok.canonical
  exact ⟨id,source,by rw [same]; exact env.mandatory⟩

end CalendarId

end JsProof.Objects.Temporal
