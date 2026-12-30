import ObjectTemporalRelationsOrder

/-!
The ISO reference day in a year-month and the reference year in a
month-day participate in comparisons. The time fields keep all nine
decimal places. Instant and ZonedDateTime use exact epoch nanoseconds.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.Relations
open Values (Number Text)

def dateFields (d : Date) : List Int := [d.year,d.month,d.day]

def timeFields (t : Time) : List Int :=
  [t.hour,t.minute,t.second,t.millisecond,t.microsecond,t.nanosecond]

def fields : Payload → List Int
  | .instant ns | .zonedUTC ns => [ns]
  | .date d | .yearMonth d | .monthDay d => dateFields d
  | .dateTime d t => dateFields d ++ timeFields t
  | .time t => timeFields t
  | .duration _ => []

theorem extractDates {d e : Date} {xs ys : List Int}
    (eq : dateFields d ++ xs = dateFields e ++ ys) : d = e ∧ xs = ys := by
  cases d
  cases e
  simp only [dateFields,List.cons_append,List.nil_append,List.cons.injEq,Int.natCast_inj] at eq
  obtain ⟨rfl,rfl,rfl,h⟩ := eq
  exact ⟨rfl,h⟩

theorem faithfulDate {d e : Date} (eq : dateFields d = dateFields e) : d = e :=
  (extractDates (congrArg (· ++ []) eq)).1

theorem faithfulTime {t u : Time} (eq : timeFields t = timeFields u) : t = u := by
  cases t
  cases u
  simp only [timeFields,List.cons.injEq,Int.natCast_inj] at eq
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,_⟩ := eq
  rfl

variable {a b : Payload}

theorem faithful (family : a.family = b.family) (ok : a.family ≠ .duration)
    (same : fields a = fields b) : a = b := by
  cases a <;> cases b <;> cases family
  case instant.instant | zonedUTC.zonedUTC =>
    exact congrArg _ (List.cons.inj same).1
  case date.date | yearMonth.yearMonth | monthDay.monthDay =>
    exact congrArg _ (faithfulDate same)
  case time.time => exact congrArg _ (faithfulTime same)
  case dateTime.dateTime =>
    obtain ⟨rfl,h⟩ := extractDates same
    cases faithfulTime h
    rfl
  case duration.duration => exact (ok rfl).elim

theorem equal_iff (family : a.family = b.family) (ok : a.family ≠ .duration) :
    compareFields (fields a) (fields b) = some 0 ↔ a = b := by
  rw [zero_iff]
  exact ⟨faithful family ok,congrArg fields⟩

end JsProof.Objects.Temporal.Relations
