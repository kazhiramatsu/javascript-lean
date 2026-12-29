import Test262MathRoundCounter

/-!
A relational trace preserves the last assignment, checks the exception branch by Number strict equality, and performs one final failing comparison. The first descending iteration makes its assertion necessary.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.MathRound
open JsProof.Values
open Compound.ArithmeticNumber (sum quotient)
open MathIntegral (eval Rounded)
open MathDual (Small tenth)

def argument (x : Number) (s : Bool) (n : Nat) : Number :=
  if selected s n then x else tenth (index s n)

def Assigned (s : Bool) (n : Nat) (x v : Number) : Prop :=
  (selected s n = true ∧ v = x) ∨
  (selected s n = false ∧ quotient (.ofInt (index s n)) (.ofInt 10) = some v ∧
    Decimal.Rounded (decide (index s n < 0)) n 10 v)

structure Iteration (s : Bool) (n : Nat) (x : Number) : Prop where
  assigned : Assigned s n x (argument x s n)
  assertion : Compared (argument x s n)
  update : sum (.ofInt (index s n)) (.ofInt (delta s)) = some (.ofInt (index s (n+1)))

theorem regular {s : Bool} (bound : n ≤ 1000) (start : s = true → 5 ≤ n)
    (ordinary : selected s n = false) : Compared (tenth (index s n)) := by
  apply compare_tenth
  · rw [abs_index]; exact bound
  · intro neg
    rw [abs_index]
    cases s
    · exact False.elim (Int.not_lt_of_ge (Int.natCast_nonneg n) neg)
    · apply Nat.succ_le_of_lt
      apply Nat.lt_of_le_of_ne (start rfl)
      intro eq
      have bad := (selected_iff true bound).mpr ⟨rfl,eq.symm⟩
      rw [ordinary] at bad
      cases bad

theorem iteration {s : Bool} (bound : n ≤ 1000) (start : s = true → 5 ≤ n)
    (first : Compared x) : Iteration s n x := by
  cases eq : selected s n with
  | true =>
    have chosen : argument x s n = x := ite_eq_left eq
    exact ⟨.inl ⟨eq,chosen⟩,chosen.symm ▸ first,added s bound⟩
  | false =>
    have chosen : argument x s n = tenth (index s n) :=
      ite_eq_right (Bool.eq_false_iff.mp eq)
    have exactValue := MathDual.rounded (index s n)
    rw [abs_index] at exactValue
    refine ⟨.inr ⟨eq,?_,?_⟩,?_,added s bound⟩
    · rw [chosen]; exact MathDual.divided (small s (Nat.le_succ_of_le bound))
    · rw [chosen]; exact exactValue
    · rw [chosen]; exact regular bound start eq

inductive Walk (s : Bool) (limit : Nat) (x : Number) :
    Nat → Option Number → Nat → Option Number → Prop
  | stop : test s i limit = false → Walk s limit x i old 0 old
  | step : test s i limit = true → Iteration s i x →
      Walk s limit x (i+1) (some (argument x s i)) n last →
      Walk s limit x i old (n+1) last

theorem Walk.unique (a : Walk s m x i old n v) (b : Walk s m x i old k w) :
    n = k ∧ v = w := by
  induction a generalizing k w with
  | stop test =>
    cases b with
    | stop => exact ⟨rfl,rfl⟩
    | step yes => rw [test] at yes; cases yes
  | step test _ _ ih =>
    cases b with
    | stop no => rw [test] at no; cases no
    | step _ _ rest =>
      obtain ⟨rfl,rfl⟩ := ih rest
      exact ⟨rfl,rfl⟩

def last (x : Number) (s : Bool) (limit : Nat) (old : Option Number) : Nat → Option Number
  | 0 => old
  | _ + 1 => some (argument x s limit)

theorem walk {s : Bool} (old : Option Number)
    (bound : limit ≤ 1000) (start : s = true → 5 ≤ i)
    (done : i+n = limit+1) (first : Compared x) :
    Walk s limit x i old n (last x s limit old n) := by
  have endOk := Nat.le_succ_of_le bound
  induction n generalizing i old with
  | zero =>
    have eq : i = limit+1 := done
    subst i
    have no := mt (test_iff s (Nat.succ_le_succ bound) endOk).mp (Nat.not_succ_le_self limit)
    exact .stop (Bool.eq_false_iff.mpr no)
  | succ n ih =>
    have before := Nat.succ.inj done
    have le := Nat.le_trans (Nat.le_add_right i n) (Nat.le_of_eq before)
    have small := Nat.le_trans le bound
    refine .step ((test_iff s (Nat.le_succ_of_le small) endOk).mpr le)
      (iteration small start first) ?_
    have rest := ih (i:=i+1) (some (argument x s i)) (fun t => Nat.le_succ_of_le (start t))
      (by rw [Nat.add_right_comm]; exact done)
    cases n with
    | zero =>
      have eq : i = limit := before
      subst i
      exact rest
    | succ => exact rest

theorem Walk.initial (h : Walk true m x 5 old (n+1) v) : Compared x := by
  cases h with
  | step _ one _ =>
    have a := one.assertion
    rw [argument,show selected true 5 = true from rfl] at a
    exact a

end JsProof.Test262.MathRound
