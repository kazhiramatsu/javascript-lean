import ObjectTemporalCarrySettings

/-!
Use actual calendar distances to neighboring month boundaries.
The step divides twelve, so the grid restarts on each whole year.
For ties to even the quotient parity must restart there too.
Anchors up to day 28 avoid an implicit end-of-month clamp.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.Carry
open Values (Number Text)
open Objects.Temporal.Options (Measure Field)
open Objects.Temporal.Rounding (Mode Civil orient direction)
open Precision (Settings Fields)

open Rounding (toward gap edge enclosed proposeIndex suitable Shift)

def stepOK (mode : Mode) (k : Nat) :=
  decide (0 < k ∧ 12 % k = 0 ∧ (mode = .halfEven → 12 / k % 2 = 0))

def close (a b : Civil) (k : Int) (back : Bool) (q : Int) :=
  decide (a.date.day ≤ 28 ∧ 0 ≤ q) &&
    suitable a k (orient back q) && suitable a k (orient back (q+1)) &&
    decide (0 ≤ gap back (edge a k back q) b ∧ 0 < gap back b (edge a k back (q+1)))

structure Interval (a b : Civil) (k : Int) (back : Bool) (q : Int) : Prop where
  stableDay : a.date.day ≤ 28
  index : 0 ≤ q
  first : Shift a k (orient back q) (edge a k back q)
  second : Shift a k (orient back (q+1)) (edge a k back (q+1))
  atLeast : 0 ≤ gap back (edge a k back q) b
  below : 0 < gap back b (edge a k back (q+1))

theorem interval {a b k back q} (ok : close a b k back q = true) : Interval a b k back q := by
  simp only [close,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨short,q0⟩,first⟩,second⟩,last⟩ := ok
  exact ⟨short,q0,Rounding.suitable_shift first,Rounding.suitable_shift second,last.1,last.2⟩

def months (m : Mode) (increment : Nat) (a b : Civil) : Option Int :=
  let back := toward a b
  let k : Int := increment
  let q := proposeIndex a b 1 back / k
  if stepOK m increment && close a b k back q then
    some (k * orient back (Rounding.chooseIndex m a b k back q))
  else none

structure Chosen (m : Mode) (increment : Nat) (a b : Civil) (n : Int) : Prop where
  positive : 0 < increment
  aligns : 12 % increment = 0
  parity : m = .halfEven → 12 / increment % 2 = 0
  bounds : ∃ q, Interval a b increment (toward a b) q ∧
    n = (increment : Int) * orient (toward a b)
      (Rounding.chooseIndex m a b increment (toward a b) q)

theorem chosen {m inc a b n} (ok : months m inc a b = some n) : Chosen m inc a b n := by
  unfold months at ok
  dsimp only at ok
  split at ok
  · next pass =>
    obtain ⟨step,whereIs⟩ := Bool.and_eq_true_iff.mp pass
    obtain ⟨pos,divide,even⟩ := of_decide_eq_true step
    exact ⟨pos,divide,even,_,interval whereIs,(Option.some.inj ok).symm⟩
  · cases ok

theorem rescale {a b k n} (h : Shift a k n b) : Shift a 1 (k * n) b := by
  refine ⟨?_,?_,h.valid⟩
  · rw [Civil.shift,Int.one_mul]
    exact h.add
  · rw [Int.one_mul]
    exact h.index

theorem Chosen.endpoint {m inc a b n} (h : Chosen m inc a b n) :
    ∃ t, Shift a 1 n t := by
  obtain ⟨q,win,hq⟩ := h.bounds
  rw [hq,Rounding.chooseIndex]
  rcases Rounding.choose_bounds (m.unsigned (toward a b)) q
    (gap (toward a b) (edge a inc (toward a b) q) b)
    (gap (toward a b) b (edge a inc (toward a b) (q+1))) with near | far
  · rw [near]
    exact ⟨_,rescale win.first⟩
  · rw [far]
    exact ⟨_,rescale win.second⟩

end JsProof.Objects.Temporal.Carry
