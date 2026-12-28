import Test262JumpSumLoop

/-!
Trace lengths count the last test as well. Reaching a break skips the update, whereas a continue performs it and tests once more. The closed form is valid from every admissible starting index.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.JumpSum
open GeneratorMeta (V num)
open TryLoop (Trace Step)
open Values (Number)

variable {limit : Nat}

theorem advanced {mode i sum} (fits : i+1 ≤ 2^53) :
    (machine limit mode).update ⟨i,sum⟩ = some ⟨i+1,sum⟩ := by
  dsimp only [machine]
  rw [ite_eq_left fits]

theorem prior {m} (terms : m+1 ≤ limit) (short : limit ≤ 2^53) (fits : triangle m ≤ 2^53)
    (distance k : Nat) (atStop : k+distance = m) (previous : V) :
    Trace (machine limit (.stopAfter m)) (distance+1) true previous (sums k)
      (.normal (some .undef),sums m) := by
  have stopSafe := Nat.le_trans terms short
  induction distance generalizing k previous with
  | zero =>
    cases (show k = m from atStop)
    have testHit : (machine limit (.stopAfter m)).condition true (sums m) = some true :=
      enter (s := sums m) terms short
    exact .done (TryLoop.break_skips (slot := some Objects.Value.undef) (t := sums m) (v := previous) testHit (stop_effect stopSafe))
  | succ d ih =>
    have early : k < m := by rw [← atStop];exact Nat.lt_add_of_pos_right (Nat.succ_pos _)
    have next : k+1+d = m := by rw [Nat.add_assoc,Nat.add_comm 1 d];exact atStop
    have inRange : k+1 ≤ limit := Nat.le_trans early (Nat.le_trans (Nat.le_succ _) terms)
    have ok : k+1+1 ≤ 2^53 := Nat.le_trans (Nat.succ_le_succ early) stopSafe
    have hit : Step (machine limit (.stopAfter m)) true previous (sums k)
        (.more (num (triangle (k+1))) (sums (k+1))) :=
      .more (enter (s := sums k) inRange short) (before_break early stopSafe fits)
        rfl (advanced ok)
    exact .more hit (ih _ next _)

theorem continued (small : limit+1 ≤ 2^53) (distance k : Nat) (atEnd : k+distance = limit) :
    Trace (machine limit .skipAll) (distance+1) true .undef (skipped k)
      (.normal (some .undef),skipped limit) := by
  have short := Nat.le_trans (Nat.le_succ limit) small
  induction distance generalizing k with
  | zero =>
    cases (show k = limit from atEnd)
    have outside : test limit (skipped limit) = some false := by
      rw [test,Number.natural_le (show (skipped limit).i ≤ 2^53 from small) short,
        decide_eq_false (show ¬ (skipped limit).i ≤ limit from Nat.not_succ_le_self limit)]
    exact .done (.stopped outside)
  | succ d ih =>
    have early : k < limit := by rw [← atEnd];exact Nat.lt_add_of_pos_right (Nat.succ_pos _)
    have next : k+1+d = limit := by rw [Nat.add_assoc,Nat.add_comm 1 d];exact atEnd
    have ok : k+1+1 ≤ 2^53 := Nat.le_trans (Nat.succ_le_succ early) small
    have step : Step (machine limit .skipAll) true .undef (skipped k)
        (.more .undef (skipped (k+1))) :=
      .more (e := .next none (some .undef)) (t := skipped k) (enter (s := skipped k) early short)
        rfl rfl (advanced ok)
    exact .more step (ih _ next)

end JsProof.Test262.JumpSum
