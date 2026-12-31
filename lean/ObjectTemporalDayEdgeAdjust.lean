import ObjectTemporalDayEdgeTime

/-!
Rounding with prefer tests the rounded wall date before applying the offset. Day rounding reads both boundaries in order. withPlainTime balances an explicit time before range checking it.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.DayEdge
open Values (Number Text)

open RoundGuard (Settings wall Wall)
open ISO.Bounds (zoneNS)

def roundedLocal (p : Local) (y : Int) := p.civil.date.epochDays * nsPerDay + y

def afterRound (p : Local) (y : Int) : Bool :=
  let n := roundedLocal p y
  !(daysOK n && usable (n - zoneNS p.key))

inductive InvalidRound (p : Local) (y : Int) : Prop
  | wall : ¬ (roundedLocal p y / nsPerDay).natAbs ≤ 100000000 → InvalidRound p y
  | balanced : (roundedLocal p y / nsPerDay).natAbs ≤ 100000000 →
      Outside (roundedLocal p y - zoneNS p.key) → InvalidRound p y

theorem invalidRound {p y} (ok : afterRound p y = true) : InvalidRound p y := by
  unfold afterRound at ok
  dsimp only at ok
  cases d : daysOK (roundedLocal p y) with
  | false => exact .wall (of_decide_eq_false d)
  | true =>
    rw [d,Bool.true_and,Bool.not_eq_true'] at ok
    exact .balanced (of_decide_eq_true d) (rejected ok)

def roundFails (s : Settings) (p : Local) : Bool :=
  if s.unit = .day then twoDays p
  else (wall s p.civil.time.ns).any (afterRound p)

inductive RoundFailure (s : Settings) (p : Local) : Prop
  | day : s.unit = .day → FailedDay p → RoundFailure s p
  | time {y} : s.unit ≠ .day → Wall s p.civil.time.ns y →
      InvalidRound p y → RoundFailure s p

theorem roundFailure {s p} (ok : roundFails s p = true) : RoundFailure s p := by
  unfold roundFails at ok
  by_cases d : s.unit = .day
  · rw [ite_eq_left d] at ok
    exact .day d (failedDay ok)
  · rw [ite_eq_right d] at ok
    cases h : wall s p.civil.time.ns with
    | none => rw [h] at ok; cases ok
    | some y =>
      rw [h] at ok
      exact .time d (RoundGuard.walls h) (invalidRound ok)

/-- An absent argument requests the start of the local day.
    An explicit clock follows ToTemporalTime and GetEpochNanosecondsFor. -/
def withTime (p : Local) : Option Text → Bool
  | none => !(usable p.start)
  | some raw =>
    match ISO.clock true raw with
    | some (t,[]) => t.valid && !(usable (p.combine 0 t.ns))
    | _ => false

inductive TimeFailure (p : Local) : Option Text → Prop
  | missing : Outside p.start → TimeFailure p none
  | explicit {raw t} : ISO.clock true raw = some (t,[]) → t.valid = true →
      Outside (p.combine 0 t.ns) → TimeFailure p (some raw)

theorem timeFailure {p arg} (ok : withTime p arg = true) : TimeFailure p arg := by
  cases arg with
  | none =>
    rw [withTime,Bool.not_eq_true'] at ok
    exact .missing (rejected ok)
  | some raw =>
    rw [withTime] at ok
    cases h : ISO.clock true raw with
    | none => rw [h] at ok; cases ok
    | some pair =>
      obtain ⟨t,rest⟩ := pair
      cases rest with
      | cons => rw [h] at ok; cases ok
      | nil =>
        rw [h] at ok
        have both := Bool.and_eq_true_iff.mp ok
        have fail := both.2
        rw [Bool.not_eq_true'] at fail
        exact .explicit h both.1 (rejected fail)

end JsProof.Objects.Temporal.DayEdge
