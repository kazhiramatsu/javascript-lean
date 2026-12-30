import ObjectTemporalRoundGuardValue

/-!
A successful computation has the receiver's original brand and a valid
new payload. Clock balancing and neighboring day selection are separate
from the option validation and range exceptions.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.RoundGuard
open Values (Number Text)
open Objects.Temporal.Options (Measure Field)
open Objects.Temporal.Rounding (Mode step)

inductive Produced : Payload → Value → Prop
  | normal {p : Payload} : p.valid = true → Produced p (.normal p)
  | range {p : Payload} : p.valid = false → Produced p (.range .instant)

theorem produced (p : Payload) : Produced p (store p) := by
  cases h : p.valid with
  | true => rw [store,h]; exact .normal h
  | false => rw [store,h]; exact .range h

inductive Calculated (s : Settings) (off : Int) : Payload → Value → Prop
  | instant {x y v} : Solar s x y → Produced (.instant y) v →
      Calculated s off (.instant x) v
  | boundary {x edge} : bounds s.unit x off = some edge →
      Calculated s off (.zonedUTC x) (.range edge)
  | zoned {x y v} : bounds s.unit x off = none →
      Wall s ((x + off) % nsPerDay) y → Produced (.zonedUTC (midnight x off + y)) v →
      Calculated s off (.zonedUTC x) v
  | time {x : Time} {n y v} : Wall s x.ns n →
      Rounding.Balanced n y → Produced (.time y) v → Calculated s off (.time x) v
  | dateTime {d} {x : Time} {n e y v} : Wall s x.ns n → Rounding.advance d n = some e →
      Rounding.Balanced n y → Produced (.dateTime e y) v → Calculated s off (.dateTime d x) v

theorem calculated {s off p v} (ok : stage s off p = some v) : Calculated s off p v := by
  cases p <;> rw [stage] at ok
  case instant x =>
    cases a : solarRound s x <;> rw [a] at ok <;> cases ok
    exact .instant (rounded a) (produced _)
  case zonedUTC x =>
    cases a : bounds s.unit x off with
    | some edge =>
      rw [a] at ok
      cases ok
      exact .boundary a
    | none =>
      rw [a] at ok
      dsimp only at ok
      cases b : wall s ((x + off) % nsPerDay) <;> rw [b] at ok <;> cases ok
      exact .zoned a (walls b) (produced _)
  case time x =>
    cases a : wall s x.ns with
    | none => rw [a] at ok; cases ok
    | some n =>
      rw [a] at ok
      simp only [bind,Option.bind] at ok
      cases b : Rounding.checkedClock n <;> rw [b] at ok <;> cases ok
      exact .time (walls a) (Rounding.balanced b) (produced _)
  case dateTime d x =>
    cases a : wall s x.ns with
    | none => rw [a] at ok; cases ok
    | some n =>
      rw [a] at ok
      simp only [bind,Option.bind] at ok
      cases b : Rounding.advance d n with
      | none => rw [b] at ok; cases ok
      | some e =>
        rw [b] at ok
        dsimp only at ok
        cases c : Rounding.checkedClock n <;> rw [c] at ok <;> cases ok
        exact .dateTime (walls a) b (Rounding.balanced c) (produced _)
  all_goals cases ok

theorem Calculated.normal {s off p v} (h : Calculated s off p (.normal v)) :
    v.valid = true ∧ v.family = p.family := by
  cases h with
  | instant _ made | time _ _ made | dateTime _ _ _ made | zoned _ _ made =>
    cases made with | normal hit => exact ⟨hit,rfl⟩

end JsProof.Objects.Temporal.RoundGuard
