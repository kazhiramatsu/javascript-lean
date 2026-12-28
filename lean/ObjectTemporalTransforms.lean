import ObjectTemporalFullDuration
import ObjectTemporalRoundCivil
import ObjectTemporalRoundApply
import ObjectTemporalBalanceLaws
import ObjectTemporalZoneParse

/-!
ISO transformations with one integral component or a rounding unit.
The accepted fragment checks date boundaries after the operation.
A day is 24 hours only for the UTC and fixed-offset inputs here.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.Transform
open Rounding
open Values (Text)

def mapDuration (f : Int → Int) (d : Duration) : Duration :=
  ⟨f d.years, f d.months, f d.weeks, f d.days, f d.hours, f d.minutes,
    f d.seconds, f d.milliseconds, f d.microseconds, f d.nanoseconds⟩

theorem mapped (f : Int → Int) (d : Duration) :
    (mapDuration f d).fields = d.fields.map f := rfl

def hasDays (d : Duration) : Bool :=
  decide (d.years = 0 ∧ d.months = 0 ∧ d.weeks = 0 ∧ d.days ≠ 0)

def byTime (d : Duration) (n : Int) : Option Duration :=
  if hasDays d then ISO.Bounds.verified .day n else none

theorem byTime_exact {d n b} (ok : byTime d n = some b) :
    b.valid = true ∧ b.normalized = n := by
  cases day : hasDays d with
  | false => simp [byTime,day] at ok
  | true =>
    have hit : ISO.Bounds.verified .day n = some b := by
      simpa [byTime,day] using ok
    have h := ISO.Bounds.balanced_iff.mp hit
    exact ⟨h.valid,h.exact⟩

def nanoseconds (amount : Int) : Payload → Option Payload
  | .duration d => do return .duration (← byTime d (d.normalized + amount))
  | .instant x => some (.instant (x + amount))
  | .zonedUTC x => some (.zonedUTC (x + amount))
  | .dateTime d t => do
    let a ← utc (d.utc t + amount)
    return .dateTime a.date a.time
  | .time t => do return .time (← checkedClock (t.ns + amount))
  | _ => none

def shift (key : String) (amount : Int) (v : Payload) : Option Payload := do
  if key = "nanoseconds" then return ← nanoseconds amount v
  match v with
  | .date d =>
    guard (key = "days")
    let a ← utc (d.utc {} + amount * nsPerDay)
    return .date a.date
  | .yearMonth d =>
    guard (key = "months" ∧ d.day = 1)
    return .yearMonth ((Civil.mk d {}).months amount).date
  | _ => none

def round (mode : Mode) : Payload → Option Payload
  | .duration d => do
    let target := signed mode d.normalized nsPerSecond
    return .duration (← byTime d target)
  | x => compute mode .second 0 x

theorem round_time {mode d x} (ok : round mode (.duration d) = some x) :
    ∃ b, x = .duration b ∧ b.valid = true ∧
      b.normalized = signed mode d.normalized nsPerSecond := by
  rw [round] at ok
  dsimp only at ok
  cases hit : byTime d (signed mode d.normalized nsPerSecond) with
  | none => rw [hit] at ok; cases ok
  | some b =>
    rw [hit] at ok
    cases ok
    exact ⟨b,rfl,byTime_exact hit⟩

def replace (key : String) (amount : Int) (v : Payload) : Option Payload := do
  match v with
  | .duration d =>
    guard (key = "nanoseconds")
    return .duration {d with nanoseconds := amount}
  | .zonedUTC ns =>
    guard (key = "year")
    let a ← utc ns
    let d := {a.date with year := amount}
    guard (d.valid)
    return .zonedUTC (d.utc a.time)
  | .yearMonth d =>
    guard (key = "month" ∧ 1 ≤ amount ∧ amount ≤ 12 ∧ d.day = 1)
    return .yearMonth {d with month := amount.toNat}
  | .monthDay d | .date d =>
    guard (key = "day" ∧ 1 ≤ amount ∧ amount ≤ days d.year d.month)
    let y := {d with day := amount.toNat}
    return if v.family = .date then .date y else .monthDay y
  | .time t | .dateTime _ t =>
    guard (key = "nanosecond" ∧ 0 ≤ amount ∧ amount < 1000)
    let u := {t with nanosecond := amount.toNat}
    if let .dateTime d _ := v then return .dateTime d u
    return .time u
  | _ => none

def replaceTime (x : Text) (v : Payload) : Option Payload := do
  let ⟨.time t,_⟩ ← ISO.convert .time x | none
  match v with
  | .dateTime d _ => return .dateTime d t
  | .zonedUTC ns => return .zonedUTC (ns / nsPerDay * nsPerDay + t.ns)
  | _ => none

end JsProof.Objects.Temporal.Transform
