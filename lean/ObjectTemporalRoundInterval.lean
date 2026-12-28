import ObjectTemporalRound

/-!
Characterize a rounded result using only the two consecutive
multiples enclosing its input. The characterization never divides the
input, and is unique for every positive step.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
namespace JsProof.Objects.Temporal.Rounding
open Values (Text)
open Options (Measure Field ascii)

variable {x k q y z : Int} {r : Rule}

structure Interval (x k q : Int) : Prop where
  positive : 0 < k
  low : q * k ≤ x
  high : x < (q + 1) * k

theorem interval (x : Int) (ok : 0 < k) : Interval x k (x / k) :=
  ⟨ok,Int.ediv_mul_le x (Int.ne_of_gt ok),Int.lt_ediv_add_one_mul_self x ok⟩

theorem Interval.index (h : Interval x k q) : q = x / k :=
  Int.le_antisymm ((Int.le_ediv_iff_mul_le h.positive).mpr h.low)
    (Int.le_of_lt_add_one ((Int.ediv_lt_iff_lt_mul h.positive).mpr h.high))

theorem Interval.gaps (h : Interval x k q) :
    x - q * k = x % k ∧ (q + 1) * k - x = k - x % k := by
  rw [h.index]
  have e := Int.emod_add_mul_ediv x k
  rw [Int.mul_comm k] at e
  constructor
  · exact congrArg (· - x / k * k) e.symm |>.trans (Int.add_sub_cancel _ _)
  · rw [Int.add_mul,Int.one_mul,Int.add_comm]
    exact (congrArg (fun a => k + x/k*k - a) e.symm).trans (by
      rw [Int.add_comm (x % k), ← Int.sub_sub, Int.add_sub_cancel])

inductive Chosen (r : Rule) (x k y : Int) : Prop where
  | atIndex (q : Int) (bracket : Interval x k q)
      (result : y = r.choose q (x - q*k) ((q+1)*k - x) * k) : Chosen r x k y

theorem rounded_iff (pos : 0 < k) : rounded r x k = y ↔ Chosen r x k y := by
  constructor
  · intro hit
    have h := interval x pos
    refine .atIndex _ h ?_
    rw [h.gaps.1,h.gaps.2]
    exact hit.symm
  · rintro ⟨q,h,result⟩
    rw [h.gaps.1,h.gaps.2,h.index] at result
    exact result.symm

theorem Chosen.unique (a : Chosen r x k y) (b : Chosen r x k z) : y = z := by
  obtain ⟨q,h,e⟩ := a
  obtain ⟨t,g,d⟩ := b
  rw [h.index] at e
  rw [g.index] at d
  exact e.trans d.symm

theorem choose_bounds (r : Rule) (q a b : Int) :
    r.choose q a b = q ∨ r.choose q a b = q + 1 := by
  unfold Rule.choose
  cases r <;> repeat' first | split | exact .inl rfl | exact .inr rfl

theorem Chosen.neighbors (ok : Chosen r x k y) :
    ∃ q, Interval x k q ∧ (y = q*k ∨ y = (q+1)*k) := by
  obtain ⟨q,h,e⟩ := ok
  refine ⟨q,h,?_⟩
  rcases choose_bounds r q (x-q*k) ((q+1)*k-x) with l | u
  · exact .inl (e.trans (congrArg (· * k) l))
  · exact .inr (e.trans (congrArg (· * k) u))

end JsProof.Objects.Temporal.Rounding
