import ObjectTemporalRoundGuardGrid

/-!
At a fixed offset, both day boundaries must be representable before
rounding to a day. A failure at the first midnight has priority. A
sub-day result is instead checked at its own epoch coordinate.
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

inductive Edge where
  | start | finish | instant
  deriving Lean.ToExpr, DecidableEq, Repr

inductive Value where
  | normal (payload : Payload)
  | range (edge : Edge)
  deriving Lean.ToExpr, Repr

def store (p : Payload) :=
  if p.valid then Value.normal p else .range .instant

def midnight (ns offset : Int) : Int := ns - (ns + offset) % nsPerDay

def bounds (unit : Measure) (ns offset : Int) : Option Edge :=
  if unit = .day then
    let start := midnight ns offset
    if validInstant start then
      if validInstant (start + nsPerDay) then none else some .finish
    else some .start
  else none

def stage (s : Settings) (offset : Int) : Payload → Option Value
  | .instant n => do return store (.instant (← solarRound s n))
  | .zonedUTC n => do
    if let some edge := bounds s.unit n offset then return .range edge
    let x := (n + offset) % nsPerDay
    let y ← wall s x
    return store (.zonedUTC (n - x + y))
  | .time t => do
    let n ← wall s t.ns
    return store (.time (← Rounding.checkedClock n))
  | .dateTime d t => do
    let n ← wall s t.ns
    return store (.dateTime (← Rounding.advance d n) (← Rounding.checkedClock n))
  | _ => none

variable {ns offset : Int} {u : Measure}

theorem start_iff :
    bounds u ns offset = some .start ↔ u = .day ∧ validInstant (midnight ns offset) = false := by
  by_cases day : u = .day
  · subst u
    unfold bounds
    dsimp only
    cases h : validInstant (midnight ns offset) <;>
      cases e : validInstant (midnight ns offset + nsPerDay) <;> decide
  · rw [bounds,ite_eq_right day]
    exact ⟨fun h => (by cases h),fun h => (day h.1).elim⟩

theorem finish_iff :
    bounds u ns offset = some .finish ↔ u = .day ∧ validInstant (midnight ns offset) = true ∧
      validInstant (midnight ns offset + nsPerDay) = false := by
  by_cases day : u = .day
  · subst u
    unfold bounds
    dsimp only
    cases h : validInstant (midnight ns offset) <;>
      cases e : validInstant (midnight ns offset + nsPerDay) <;> decide
  · rw [bounds,ite_eq_right day]
    exact ⟨fun h => (by cases h),fun h => (day h.1).elim⟩

theorem day_interval (ns offset : Int) :
    midnight ns offset ≤ ns ∧ ns < midnight ns offset + nsPerDay := by
  have length : 0 < nsPerDay := by decide
  have lo := Int.emod_nonneg (ns+offset) (Int.ne_of_gt length)
  have hi := Int.emod_lt_of_pos (ns+offset) length
  refine ⟨Int.sub_le_self _ lo,?_⟩
  have less := Int.add_lt_add_left hi (ns - (ns+offset)%nsPerDay)
  rw [Int.sub_add_cancel] at less
  exact less

theorem exclusive_end :
    bounds .day Objects.Temporal.limit 0 = some .finish ∧
    bounds .hour Objects.Temporal.limit 0 = none ∧
    bounds .day (-Objects.Temporal.limit) ISO.Bounds.nsHour = some .start := by decide

end JsProof.Objects.Temporal.RoundGuard
