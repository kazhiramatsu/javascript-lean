import Test262BigIntConversionState
import NumberOrder

/-! Closed string-builder loops. The induction tracks the concrete
Number comparison and the next exactly representable counter. Each
body appends the same primitive suffix to the current UTF-16 string. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.BigIntConversion
open Values

def copies (piece : Text) : Nat → Text
  | 0 => []
  | n+1 => piece ++ copies piece n

inductive Iterations (n : Nat) (piece : Text) : Nat → Text → Text → Prop where
  | exit : (Number.ofNat i).lt (.ofNat n) = false →
      Iterations n piece i s s
  | step : (Number.ofNat i).lt (.ofNat n) = true →
      (Number.ofNat (i+1)).finiteUnits = some (false,(i+1)*2^1074) →
      Iterations n piece (i+1) (s ++ piece) result → Iterations n piece i s result

theorem iterations {n i : Nat} (safe : n ≤ 2^53) (piece s : Text)
    (remaining : Nat) (offset : i + remaining = n) :
    Iterations n piece i s (s ++ copies piece remaining) := by
  induction remaining generalizing i s with
  | zero =>
    rw [copies,List.append_nil]
    apply Iterations.exit
    have same : i = n := offset
    subst i
    rw [Number.natural_lt safe safe,decide_eq_false_iff_not.mpr (Nat.lt_irrefl _)]
  | succ k ih =>
    have size : i < n := by
      rw [← offset]; exact Nat.lt_add_of_pos_right (Nat.zero_lt_succ _)
    have bound : i+1 ≤ 2^53 := Nat.le_trans size safe
    rw [copies,← List.append_assoc]
    refine .step ?_ (Number.natural_exact bound) (ih (s ++ piece) ?_)
    · rw [Number.natural_lt (Nat.le_of_lt (Nat.lt_of_lt_of_le size safe)) safe,
        decide_eq_true_eq]
      exact size
    · rw [Nat.succ_add];exact offset

theorem loop {n : Nat} (safe : n ≤ 2^53) (piece s : Text) :
    Iterations n piece 0 s (s ++ copies piece n) :=
  iterations safe piece s n (Nat.zero_add n)

theorem loop_unique (left : Iterations n piece i s a)
    (right : Iterations n piece i s b) : a = b := by
  induction left with
  | exit done =>
    cases right with
    | exit => rfl
    | step more => rw [done] at more;cases more
  | step more _ _ ih =>
    cases right with
    | exit done => rw [done] at more;cases more
    | step _ _ next => exact ih next

end JsProof.Test262.BigIntConversion
