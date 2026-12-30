import ObjectTemporalFractionalDigitsRender
import ObjectTemporalRoundApply

/-!
Recover the increment and the unit from decimal width. Wall clocks
round only the selected component and lower fields. Both instant
displays use the unsigned rounding mode on the epoch coordinate.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.DisplayRound
open Values (Number Text)
open Rounding (Mode localNs Interval window Difference signed interval positive_window signed_iff
  Chosen instant rounded_iff)
open Objects.Temporal.Options (Measure)

def unit (n : Nat) : Measure :=
  if n = 0 then .second
  else if n ≤ 3 then .millisecond else if n ≤ 6 then .microsecond else .nanosecond

def increment (n : Nat) : Int := 10 ^ (if n = 0 then 0 else if n ≤ 3 then 3-n
  else if n ≤ 6 then 6-n else 9-n)

theorem quantum {n : Nat} (ok : n ≤ 9) :
    ∃ ns, Rounding.step (unit n) = some ns ∧ 0 < increment n ∧
      increment n * ns = FractionalDigits.step n := by
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => exact ⟨_,rfl,by decide,rfl⟩
  | n+10 => exact False.elim (Nat.not_succ_le_self 9 (Nat.le_trans (Nat.le_add_left _ n) ok))

def wall (m : Mode) (n : Nat) (t : Time) :=
  localNs m (unit n) (FractionalDigits.step n) t.ns

structure WallStep (m : Mode) (n : Nat) (t : Time) (y : Int) : Prop where
  day : 0 ≤ (t.ns : Int) ∧ (t.ns : Int) < nsPerDay
  result : ∃ q rest, Interval t.ns (window (unit n)) q ∧
    Difference m (t.ns - q * window (unit n)) (FractionalDigits.step n) rest ∧
    y = q * window (unit n) + rest

theorem wall_step {t : Time} (m : Mode) (n : Nat)
    (ok : 0 ≤ (t.ns : Int) ∧ (t.ns : Int) < nsPerDay) : WallStep m n t (wall m n t) := by
  have h := interval (t.ns : Int) (positive_window (unit n))
  refine ⟨ok,_,signed m ((t.ns : Int) % window (unit n)) (FractionalDigits.step n),h,?_,?_⟩
  · rw [h.gaps.1]
    exact (signed_iff (FractionalDigits.positive n)).mp rfl
  · unfold wall localNs
    dsimp only
    rw [← h.gaps.1,Int.sub_sub_self]

theorem epoch_step (m : Mode) (n : Nat) (x : Int) :
    Chosen (m.unsigned false) x (FractionalDigits.step n) (instant m x (FractionalDigits.step n)) :=
  (rounded_iff (FractionalDigits.positive n)).mp rfl

end JsProof.Objects.Temporal.DisplayRound
