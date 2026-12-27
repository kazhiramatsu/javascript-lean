import Test262BigIntMethodCall
import NumberOrder

/-! The outer radix counter has exact Number comparisons and
increments. The nested letter loop compares a nonnegative BigInt
to that exact integer, and converts the sum to a single UTF-16 unit. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BigIntMethod
open Objects
open Values (Datum Number)
open BigIntWidth (Input)

def numberArg (n : Nat) := Input.direct (.primitive (.number (.ofNat n)))

theorem selected_radix (ok : BigIntRadix.Valid r) : Coerced (numberArg r) (.ok r) := by
  have actual := (allowed_number (n := .ofNat r) (r := r)).mpr
    ⟨ArraySearch.trunc_nat (Nat.le_trans ok.2 (by decide)),ok⟩
  rw [← actual]
  exact .explicit rfl (.immediate rfl) rfl

def receiver (z : Int) : Receiver := .direct (.primitive (.big z))

def charCode (n : Nat) := (DataViews.integral (Number.ofNat n)).toNat % 65536

def Letters (r first offset : Nat) :=
  BigIntRadix.Valid r ∧ (Number.ofNat r).finiteUnits = some (false,r*2^1074) ∧
  ∀ i, first ≤ i → i < r →
    (Number.ofNat (i+offset)).finiteUnits = some (false,(i+offset)*2^1074) ∧
    Called (receiver i) .toString (numberArg r) (.value (.text [charCode (i+offset)]))

theorem letters (valid : BigIntRadix.Valid r) (begin : 10 ≤ first) : Letters r first 87 := by
  refine ⟨valid,Number.natural_exact (Nat.le_trans valid.2 (by decide)),?_⟩
  intro i low high
  have small : i + 87 < 123 := Nat.add_lt_add_right (Nat.lt_of_lt_of_le high valid.2) 87
  have fits := Nat.le_trans (Nat.le_of_lt small) (by decide : 123 ≤ 2^53)
  have exactValue : DataViews.integral (Number.ofNat (i+87)) = Int.ofNat (i+87) :=
    DataViews.integral_exact (n := Int.ofNat (i+87)) fits
  refine ⟨Number.natural_exact fits,.display (.direct) (selected_radix valid) ?_⟩
  refine ⟨valid,[BigIntRadix.unit i],.first high,?_⟩
  have nonneg : ¬ ((i : Int) < 0) := Int.not_lt.mpr (Int.natCast_nonneg _)
  rw [ite_eq_right nonneg,charCode,exactValue]
  change [(i + 87) % 65536] = [BigIntRadix.unit i]
  rw [Nat.mod_eq_of_lt (Nat.lt_trans small (by decide))]
  rw [BigIntRadix.unit,ite_eq_right (Nat.not_lt.mpr (Nat.le_trans begin low)),Nat.add_comm i]

inductive Through (body : Nat → Prop) (hi : Nat) : Nat → Prop where
  | done : (Number.ofNat i).le (.ofNat hi) = false → Through body hi i
  | more : (Number.ofNat i).le (.ofNat hi) = true → body i →
      (Number.ofNat (i+1)).finiteUnits = some (false,(i+1)*2^1074) →
      Through body hi (i+1) → Through body hi i

def loop (check : Nat → Bool) : Nat → Nat → Bool
  | _,0 => true
  | i,n+1 => check i && loop check (i+1) n

theorem through {body : Nat → Prop} {check : Nat → Bool} (max : hi ≤ 36)
    (remaining : i + n = hi + 1) (ready : 2 ≤ i)
    (sound : ∀ j, i ≤ j → BigIntRadix.Valid j → check j = true → body j)
    (ok : loop check i n = true) : Through body hi i := by
  have small := Nat.le_trans max (by decide : 36 ≤ 2^53)
  have last := Nat.le_trans (Nat.succ_le_succ max) (by decide : 37 ≤ 2^53)
  induction n generalizing i with
  | zero =>
    have eq : i = hi+1 := remaining
    subst i
    apply Through.done
    rw [Number.natural_le last small,decide_eq_false_iff_not.mpr (Nat.not_succ_le_self _)]
  | succ n ih =>
    have lt : i < hi+1 := by
      rw [← remaining]
      exact Nat.lt_add_of_pos_right (Nat.zero_lt_succ _)
    have le := Nat.le_of_lt_succ lt
    have bound := Nat.le_trans le small
    rw [loop,Bool.and_eq_true] at ok
    refine .more ?_ (sound _ (Nat.le_refl _) ⟨ready,Nat.le_trans le max⟩ ok.1)
      (Number.natural_exact (Nat.le_trans lt last)) ?_
    · rw [Number.natural_le bound small,decide_eq_true_eq];exact le
    · refine ih ?_ (Nat.le_succ_of_le ready) ?_ ok.2
      · rw [Nat.succ_add];exact remaining
      · intro j later;exact sound j (Nat.le_of_succ_le later)

theorem complete_loop {body : Nat → Prop} {check : Nat → Bool} (limits : 2 ≤ i ∧ i ≤ hi ∧ hi ≤ 36)
    (sound : ∀ j, i ≤ j → BigIntRadix.Valid j → check j = true → body j)
    (ok : loop check i (hi + 1 - i) = true) : Through body hi i :=
  through limits.2.2 (Nat.add_sub_of_le (Nat.le_succ_of_le limits.2.1)) limits.1 sound ok

-- For the mixed comparison i < radix, radix is a finite exact
-- integer. The mathematical comparison therefore selects precisely
-- the nonnegative BigInts below r. The counter never wraps.
inductive UpTo (r offset : Nat) : Nat → Prop where
  | stop : r ≤ i → (Number.ofNat r).finiteUnits = some (false,r*2^1074) → UpTo r offset i
  | step : i < r → (Number.ofNat r).finiteUnits = some (false,r*2^1074) →
      (Number.ofNat (i+offset)).finiteUnits = some (false,(i+offset)*2^1074) →
      Called (receiver i) .toString (numberArg r) (.value (.text [charCode (i+offset)])) →
      UpTo r offset (i+1) → UpTo r offset i

theorem finite_letters (matched : Letters r first offset) (size : first + n = r) :
    UpTo r offset first := by
  induction n generalizing first with
  | zero => exact .stop (Nat.le_of_eq size.symm) matched.2.1
  | succ n ih =>
    have more : first < r := by rw [← size];exact Nat.lt_add_of_pos_right (Nat.zero_lt_succ _)
    obtain ⟨exactCode,called⟩ := matched.2.2 _ (Nat.le_refl _) more
    refine .step more matched.2.1 exactCode called (ih ?_ ?_)
    · exact ⟨matched.1,matched.2.1,fun _ lower => matched.2.2 _ (Nat.le_of_succ_le lower)⟩
    · rw [Nat.succ_add];exact size

theorem Letters.iterates (matched : Letters r first offset) : UpTo r offset first := by
  by_cases more : first ≤ r
  · exact finite_letters matched (Nat.add_sub_of_le more)
  · exact .stop (Nat.le_of_lt (Nat.lt_of_not_le more)) matched.2.1

end JsProof.Test262.BigIntMethod
