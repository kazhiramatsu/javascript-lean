import ObjectTemporalBoundsLaws

/-!
Default difference units of Instant, ZonedDateTime, PlainDateTime,
PlainDate and PlainYearMonth. Keep the sign on every field by dividing
toward zero. The next module proves exact recombination.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Objects.Temporal.ISO.Bounds
open Values

inductive Unit where
  | year | day | hour | second
  deriving Repr, DecidableEq, Lean.ToExpr

def nsHour : Int := 3600 * nsPerSecond

def decompose (unit : Unit) (delta : Int) : Duration :=
  let days := if unit = .day then delta.tdiv nsPerDay else 0
  let time := delta - days * nsPerDay
  let hours := if unit = .second then 0 else time.tdiv nsHour
  let rest := time - hours * nsHour
  let minutes := if unit = .second then 0 else rest.tdiv (60 * nsPerSecond)
  let whole := rest - minutes * 60 * nsPerSecond
  let fraction := whole.tmod nsPerSecond
  let last := fraction.tmod 1000000
  {days, hours, minutes, seconds := whole.tdiv nsPerSecond
   milliseconds := fraction.tdiv 1000000, microseconds := last.tdiv 1000,
   nanoseconds := last.tmod 1000}

def balance : Unit → Int → Duration
  | .year,delta => {years := delta.tdiv 12,months := delta.tmod 12}
  | unit,delta => decompose unit delta

def total (unit : Unit) (d : Duration) : Int :=
  if unit = .year then d.years * 12 + d.months else d.normalized

def Unit.ofFamily : Family → Unit
  | .instant => .second
  | .zonedDateTime => .hour
  | .yearMonth => .year
  | _ => .day

def metric : Payload → Option Int
  | .instant n | .zonedUTC n => some n
  | .date d => some (d.epochDays * nsPerDay)
  | .dateTime d t => some (d.utc t)
  | .yearMonth d => some (12 * d.year + d.month)
  | _ => none

def refOK : Payload → Bool
  | .yearMonth d => ({d with day := 1} : Date).date
  | _ => true

theorem first_day_required :
    (Date.mk (-271821) 4 1).yearMonth = true ∧
    refOK (.yearMonth ⟨-271821,4,1⟩) = false ∧
    refOK (.yearMonth ⟨-271821,5,1⟩) = true := by decide

end JsProof.Objects.Temporal.ISO.Bounds
