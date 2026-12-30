import ObjectTemporalZoneParse
import ObjectTemporalBounds
import ObjectTemporalRoundCivil
import ObjectTemporalTimeDesignatorParse
import ObjectTemporalRoundGuardGrid

/-!
For ZonedDateTime with UTC or a minute offset, obtain the exact ISO fields and reverse the offset on the requested local date. Test the balanced date before the instant. hoursInDay and round to day can fail while finding tomorrow even when the preceding midnight exists.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.DayEdge
open Values (Number Text)

open Values (Text)
open ZoneString (Zone identifier bounded)
open ISO.Bounds (zoneNS)

structure Receiver where
  epoch : Int
  label : Text
  deriving Lean.ToExpr

structure Local where
  key : Zone
  civil : Rounding.Civil
  deriving Lean.ToExpr

def locate (x : Receiver) : Option Local := do
  guard (validInstant x.epoch)
  let some (.valid k) := ZoneString.identifier x.label | none
  return ⟨k,← Rounding.utc (x.epoch + zoneNS k)⟩

structure Located (x : Receiver) (p : Local) : Prop where
  epoch : -limit ≤ x.epoch ∧ x.epoch ≤ limit
  zone : ZoneString.identifier x.label = some (.valid p.key)
  bound : bounded p.key
  fields : p.civil.date.dateTime p.civil.time = true
  offset : p.civil.epoch = x.epoch + zoneNS p.key

theorem located {x p} (ok : locate x = some p) : Located x p := by
  unfold locate at ok
  cases v : validInstant x.epoch with
  | false => rw [v] at ok; cases ok
  | true =>
    rw [v] at ok
    cases h : ZoneString.identifier x.label with
    | none => rw [h] at ok; cases ok
    | some b =>
      cases b with
      | invalid => rw [h] at ok; cases ok
      | valid k =>
        rw [h] at ok
        change (do return Local.mk k (← Rounding.utc (x.epoch + zoneNS k))) = some p at ok
        cases t : Rounding.utc (x.epoch + zoneNS k) with
        | none => rw [t] at ok; cases ok
        | some c =>
          rw [t] at ok; cases ok
          have civil := Rounding.utc_exact t
          exact ⟨(instant_iff _).mp v,h,ZoneString.valid_identifier h,civil.1,civil.2⟩

def Local.combine (p : Local) (next : Int) (time : Int) :=
  (p.civil.date.epochDays + next) * nsPerDay + time - zoneNS p.key

def Local.start (p : Local) := p.combine 0 0
def Local.tomorrow (p : Local) := p.combine 1 0

def daysOK (n : Int) := decide ((n / nsPerDay).natAbs ≤ 100000000)

def usable (n : Int) := daysOK n && validInstant n

structure InRange (n : Int) : Prop where
  days : (n / nsPerDay).natAbs ≤ 100000000
  ns : -limit ≤ n ∧ n ≤ limit

inductive Outside (n : Int) : Prop where
  | day : ¬ (n / nsPerDay).natAbs ≤ 100000000 → Outside n
  | epoch : (n / nsPerDay).natAbs ≤ 100000000 →
      ¬ (-limit ≤ n ∧ n ≤ limit) → Outside n

theorem accepted {n} (ok : usable n = true) : InRange n := by
  rw [usable,Bool.and_eq_true,daysOK,decide_eq_true_eq,instant_iff] at ok
  exact ⟨ok.1,ok.2⟩

theorem rejected {n} (bad : usable n = false) : Outside n := by
  cases d : daysOK n with
  | false => exact .day (of_decide_eq_false d)
  | true =>
    rw [usable,d,Bool.true_and] at bad
    exact .epoch (of_decide_eq_true d) (of_decide_eq_false bad)

def twoDays (p : Local) : Bool := !(usable p.start && usable p.tomorrow)

inductive FailedDay (p : Local) : Prop where
  | start : Outside p.start → FailedDay p
  | next : InRange p.start → Outside p.tomorrow → FailedDay p

theorem failedDay {p} (ok : twoDays p = true) : FailedDay p := by
  unfold twoDays at ok
  cases h : usable p.start with
  | false => exact .start (rejected h)
  | true =>
    rw [h,Bool.true_and,Bool.not_eq_true'] at ok
    exact .next (accepted h) (rejected ok)

end JsProof.Objects.Temporal.DayEdge
