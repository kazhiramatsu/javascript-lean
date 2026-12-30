import ObjectTemporalRoundGuardDecision

/-!
Scale the exact nanosecond quantum by the requested increment.
Instant rounding uses the unsigned rule from the positive direction.
Wall rounding applies the signed rule to the current unit window.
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

open Rounding (interval signed localNs positive_window)

def Settings.width (s : Settings) : Option Int := do
  let k ← step s.unit
  guard (0 < s.amount)
  return k * (s.amount : Int)

structure Quantum (s : Settings) (width : Int) : Prop where
  unit : ∃ k, step s.unit = some k ∧ width = k * (s.amount : Int)
  positive : 0 < width

variable {s : Settings} {k x y : Int}

theorem quantum (ok : s.width = some k) : Quantum s k := by
  unfold Settings.width at ok
  cases hit : step s.unit with
  | none => rw [hit] at ok; cases ok
  | some n =>
    rw [hit] at ok
    by_cases pos : 0 < s.amount
    · rw [guard,ite_eq_left pos] at ok
      cases ok
      exact ⟨⟨_,hit,rfl⟩,Int.mul_pos (Rounding.step_pos hit) (Int.ofNat_lt.mpr pos)⟩
    · rw [guard,ite_eq_right pos] at ok
      cases ok

def wall (s : Settings) (x : Int) : Option Int :=
  if 0 ≤ x ∧ x < nsPerDay then
    s.width.map (fun k => localNs s.mode s.unit k x)
  else none

structure Wall (s : Settings) (x y : Int) : Prop where
  day : 0 ≤ x ∧ x < nsPerDay
  round : ∃ k q v, Quantum s k ∧ Rounding.Interval x (Rounding.window s.unit) q ∧
    Rounding.Difference s.mode (x - q * Rounding.window s.unit) k v ∧
    y = q * Rounding.window s.unit + v

theorem walls (ok : wall s x = some y) : Wall s x y := by
  unfold wall at ok
  split at ok
  · next valid =>
      cases width : s.width with
      | none => rw [width] at ok; cases ok
      | some k =>
        rw [width] at ok
        cases ok
        have h := interval x (positive_window s.unit)
        have pos := quantum width
        have kept : x - x % Rounding.window s.unit =
            x / Rounding.window s.unit * Rounding.window s.unit := by
          rw [← h.gaps.1,Int.sub_sub_self]
        refine ⟨valid,k,_,signed s.mode (x % Rounding.window s.unit) k,pos,h,?_,?_⟩
        · rw [h.gaps.1]
          exact (Rounding.signed_iff pos.positive).mp rfl
        · unfold localNs
          dsimp only
          rw [kept]
  · cases ok

structure Solar (s : Settings) (x y : Int) : Prop where
  round : ∃ k, Quantum s k ∧ Rounding.Chosen (s.mode.unsigned false) x k y

def solarRound (s : Settings) (x : Int) :=
  s.width.map (fun k => Rounding.instant s.mode x k)

theorem rounded (ok : solarRound s x = some y) : Solar s x y := by
  unfold solarRound at ok
  cases w : s.width with
  | none => rw [w] at ok; cases ok
  | some k =>
    rw [w] at ok
    cases ok
    exact ⟨k,quantum w,(Rounding.rounded_iff (quantum w).positive).mp rfl⟩

end JsProof.Objects.Temporal.RoundGuard
