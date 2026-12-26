import Descent

/-!
Exact semantics of the triangular sum. Arithmetic in the postcondition
uses truncating integer division, just as for positive BigInt division.
There is no recursive oracle in the statement of the closed formula.
-/

set_option backward.match.sparseCases false

namespace JsProof.Descent

def sum : Scheme := ⟨0, 0, .add, 1, by decide⟩

def answer (x : Int) : Int := Int.tdiv (x * (x + 1)) 2

def nonnegative (x : Int) : Prop := 0 ≤ x

def sumPost (x y : Int) : Prop := y = answer x

private def triangular : Nat → Nat
  | 0 => 0
  | k+1 => triangular k + (k+1)

private theorem double_sum (k : Nat) : k * (k+1) = 2 * triangular k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ (k+1) (k+1), Nat.succ_mul k (k+1), ih, triangular,
      Nat.mul_add 2 (triangular k) (k+1), Nat.two_mul (k+1), Nat.add_assoc]

theorem sum_input (k : Nat) : sum.input k = k := by
  change (0 : Int) + ↑(1*k) = k
  rw [Nat.one_mul, Int.zero_add]

theorem sum_depth (x : Int) : sum.depth x = x.toNat := by
  change (x - 0).toNat / 1 = x.toNat
  rw [Int.sub_zero, Nat.div_one]

theorem sum_domain (x : Int) : sum.Reaches x ↔ 0 ≤ x := by
  rw [sum.reaches_iff, sum_depth, sum_input]
  constructor
  · intro eq
    exact Int.le_trans (Int.natCast_nonneg _) (Int.le_of_eq eq.symm)
  · exact fun h => (Int.toNat_of_nonneg h).symm

private theorem sum_fold (k : Nat) : sum.fold k = triangular k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Scheme.fold, sum_input, ih, triangular, Int.natCast_add]
    exact Int.add_comm _ _

theorem sum_formula (k : Nat) : sum.fold k = answer k := by
  rw [sum_fold]
  change (triangular k : Int) = ↑(k * (k+1) / 2 : Nat)
  rw [double_sum, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

theorem sum_exec {x : Int} (h : 0 ≤ x) : Exec sum.body x (answer x) (cost x.toNat) := by
  have exec := sum.exact_steps x.toNat
  rw [sum_input, sum_formula, Int.toNat_of_nonneg h] at exec
  exact exec

theorem sum_diverges {x : Int} (h : x < 0) : Diverges sum.body (start sum.body x) :=
  Scheme.below_base h

/-- An input has an execution to a BigInt exactly on this domain, with
    exactly this value and cost. This quantifies over all mathematical
    integers, including negative ones. -/
theorem sum_exec_iff (x y : Int) (steps : Nat) :
    Exec sum.body x y steps ↔ 0 ≤ x ∧ y = answer x ∧ steps = 18*x.toNat + 8 := by
  rw [sum.exec_iff, ← sum.reaches_iff, sum_domain, sum_depth, sum_formula]
  constructor
  · rintro ⟨ok, value, count⟩
    rw [Int.toNat_of_nonneg ok] at value
    exact ⟨ok, value, count⟩
  · rintro ⟨ok, value, count⟩
    rw [Int.toNat_of_nonneg ok]
    exact ⟨ok, value, count⟩

theorem sum_run (x : Int) (fuel : Nat) :
    run sum.body fuel (start sum.body x) =
      if 0 ≤ x ∧ 18*x.toNat + 8 ≤ fuel then .done (.big (answer x)) else .exhausted := by
  by_cases ok : 0 ≤ x
  · rw [Steps.budget (sum_exec ok) fuel]
    unfold cost
    by_cases enough : 18*x.toNat + 8 ≤ fuel
    · rw [ite_eq_left enough, ite_eq_left (And.intro ok enough)]
    · rw [ite_eq_right enough, ite_eq_right (fun yes => enough yes.2)]
  · rw [(sum_diverges (Int.lt_of_not_ge ok)).exhausted]
    simp only [ok, false_and, ite_false]

theorem sum_correct : Total sum.body nonnegative sumPost :=
  fun _ h => ⟨_, _, sum_exec h, rfl⟩

/-- The minimal step count starts at the function body with its argument
    already bound. It measures this abstract machine, independent of engines. -/
theorem sum_minimal {x : Int} (h : 0 ≤ x) :
    run sum.body (cost x.toNat) (start sum.body x) = .done (.big (answer x)) ∧
      ∀ fuel < cost x.toNat, run sum.body fuel (start sum.body x) = .exhausted :=
  ⟨Steps.enough (sum_exec h) (Nat.le_refl _),
   fun _ lt => Steps.insufficient (sum_exec h) lt⟩

def offByOne (x y : Int) := y = Int.tdiv (x * (x - 1)) 2

theorem wrong_formula : Counterexample sum.body nonnegative offByOne 1 1 26 :=
  ⟨by unfold nonnegative; decide, sum_exec (by decide : (0 : Int) ≤ 1), by unfold offByOne; decide⟩

theorem wrong_formula_refuted : ¬ Total sum.body nonnegative offByOne :=
  wrong_formula.refutes

theorem wrong_domain : ¬ Total sum.body (fun _ => True) sumPost :=
  (sum_diverges (by decide : (-1 : Int) < 0)).refutes trivial

end JsProof.Descent
