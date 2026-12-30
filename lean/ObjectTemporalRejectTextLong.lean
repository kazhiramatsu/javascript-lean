import ObjectTemporalRejectTextDuration

/-!
The integer coefficient of 310 or more copies of any nonzero digit
rounds to positive infinity. The bound holds for arbitrary input
lengths and uses the actual binary64 overflow midpoint.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.RejectText
open Values (Number Text)
open Values.Binary64 (overflowThreshold)
open DurationLiteral (Column unit)

/-- Append n copies of the digit d to a decimal accumulator. -/
def numeral (d : Nat) : Nat → Nat → Nat
  | 0,a => a
  | n+1,a => numeral d n (10*a+d)

theorem magnitude (d n a : Nat) : 10^n * a ≤ numeral d n a := by
  induction n generalizing a with
  | zero => rw [Nat.pow_zero,Nat.one_mul]; exact Nat.le_refl _
  | succ n ih =>
    rw [numeral,Nat.pow_succ,Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) (ih _)

def repeated (d n : Nat) : Text := List.replicate n (48+d)

theorem readDigits {d : Nat} (small : d ≤ 9) (n a : Nat) {t : Text}
    (stop : t.head?.any ISO.decimal = false) :
    digits a (repeated d n ++ t) = (numeral d n a,t) := by
  induction n generalizing a with
  | zero =>
    cases t with
    | nil => rfl
    | cons c cs =>
      change ISO.decimal c = false at stop
      rw [repeated,List.replicate_zero,List.nil_append,digits,stop]; rfl
  | succ n ih =>
    have dec : ISO.decimal (48+d) = true :=
      decide_eq_true ⟨Nat.le_add_right _ _,Nat.add_le_add_left small _⟩
    rw [repeated,List.replicate_succ,List.cons_append,digits,ite_eq_left dec,
      Nat.add_sub_cancel_left,numeral]
    exact ih _

theorem number {d n : Nat} (pos : 1 ≤ d) (big : 309 ≤ n) :
    overflowThreshold ≤ numeral d n d := by
  have lim : overflowThreshold ≤ 10^309 := by decide
  apply Nat.le_trans _ (magnitude d n d)
  have power := Nat.pow_le_pow_right (by decide : 0 < 10) big
  exact Nat.le_trans (Nat.le_trans lim power) (Nat.le_mul_of_pos_right _ pos)

theorem infinity {d n : Nat} (pos : 1 ≤ d) (big : 309 ≤ n) :
    Number.ofNat (numeral d n d) = Number.posInfinity :=
  (Number.overflow _).mpr (number pos big)

theorem readCoefficient {d n : Nat} (small : d ≤ 9) {t : Text}
    (stop : t.head?.any ISO.decimal = false) :
    coefficient (repeated d (n+1) ++ t) = some (numeral d n d,t) := by
  have dec : ISO.decimal (48+d) = true :=
    decide_eq_true ⟨Nat.le_add_right _ _,Nat.add_le_add_left small _⟩
  rw [repeated,List.replicate_succ,List.cons_append,coefficient,ite_eq_left dec,Nat.add_sub_cancel_left]
  exact congrArg some (readDigits small n d stop)

def long (clock : Bool) (d count u : Nat) : Text :=
  80 :: (if clock then [84] else []) ++ (repeated d count ++ [u])

theorem failStep {xs t : Text} {a : Nat}
    (read : coefficient (head 0 xs).2 = some (a,t)) (bad : overflowThreshold ≤ a) :
    step 0 xs = none := by
  have hit : scan 0 xs = none := by
    unfold scan
    simp only [read,bind,Option.bind,guard,Nat.not_lt.mpr bad,ite_false]
    rfl
  rw [step,hit]

theorem leading {d n : Nat} (small : d ≤ 9) (clock : Bool) (u : Nat) :
    (head 0 ((if clock then [84] else []) ++ (repeated d (n+1) ++ [u]))).2 =
      repeated d (n+1) ++ [u] := by
  cases clock with
  | true => rfl
  | false =>
    have lt : 48+d < 84 := Nat.lt_of_le_of_lt (Nat.add_le_add_left small 48) (by decide)
    have notAlpha : ¬ (97 ≤ 48+d ∧ 48+d ≤ 122) :=
      fun h => Nat.not_le.mpr (Nat.lt_trans lt (by decide : 84 < 97)) h.1
    change (head 0 (repeated d (n+1) ++ [u])).2 = _
    simp only [repeated,List.replicate_succ,List.cons_append,head,upper,notAlpha,
      Nat.ne_of_lt lt,ite_false]
    rfl

theorem long_invalid {d n u : Nat} (pos : 1 ≤ d) (small : d ≤ 9) (big : 309 ≤ n)
    (stop : ISO.decimal u = false) (clock : Bool) : duration (long clock d (n+1) u) = false := by
  let xs := (if clock then [84] else []) ++ (repeated d (n+1) ++ [u])
  have read : coefficient (head 0 xs).2 = some (numeral d n d,[u]) := by
    unfold xs
    rw [leading small]
    exact readCoefficient small stop
  change consume 7 0 xs = false
  rw [consume,failStep read (number pos big)]

end JsProof.Objects.Temporal.RejectText
