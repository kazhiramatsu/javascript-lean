import Test262UriBitsArithmetic

/-! An increasing index into a fresh, unmodified dense array.
The predicate describes a body that leaves the index and array intact.
Each visit witnesses the indexed element, exact binary64 comparison,
postincrement, and termination at length. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.DenseLoop
open Objects
open Values (Number)
variable {α : Type}

inductive Run (body : α → Prop) (rows : List α) : Nat → Nat → Prop where
  | stop : (Number.ofNat i).lt (.ofNat rows.length) = false → Run body rows i i
  | next : (Number.ofNat i).lt (.ofNat rows.length) = true →
      rows.drop i = x :: more → body x →
      Compound.ArithmeticNumber.run (.ofNat i) (.ofNat 1) .add = some (.ofNat (i+1)) →
      Run body rows (i+1) j → Run body rows i j

private theorem shift {rows : List α} {i : Nat} :
    rows.drop (i+1) = (rows.drop i).tail := by
  induction i generalizing rows with
  | zero => cases rows <;> rfl
  | succ k ih =>
    cases rows with
    | nil => rfl
    | cons _ xs => exact ih (rows := xs)

private theorem walk {test : α → Bool} {body : α → Prop}
    (sound : ∀ x, test x = true → body x) {rows rest : List α} {i : Nat}
    (max : rows.length ≤ 2^53) (atRow : rows.drop i = rest)
    (length : i + rest.length = rows.length)
    (ok : rest.all test = true) : Run body rows i rows.length := by
  induction rest generalizing i with
  | nil =>
    change i + 0 = rows.length at length
    rw [Nat.add_zero] at length
    rw [length]
    exact .stop (by rw [Number.natural_lt max max,decide_eq_false (Nat.lt_irrefl _)])
  | cons row rest ih =>
    obtain ⟨first,last⟩ := Bool.and_eq_true_iff.mp ok
    have len : (i+1) + rest.length = rows.length := by
      rw [Nat.add_assoc,Nat.add_comm 1]; exact length
    have lt : i < rows.length := by rw [← len];exact Nat.le_add_right _ _
    have inc := UriBits.add (x := i) (y := 1) (Nat.le_trans lt max)
    exact .next (by rw [Number.natural_lt (Nat.le_trans (Nat.le_of_lt lt) max) max,
      decide_eq_true lt]) atRow (sound row first) inc
      (ih (by rw [shift,atRow];rfl) len last)

theorem all {rows : List α} {test : α → Bool} {body : α → Prop}
    (length : rows.length ≤ 4294967295) (sound : ∀ x, test x = true → body x)
    (ok : rows.all test = true) : Run body rows 0 rows.length :=
  walk sound (Nat.le_trans length (by decide)) rfl (Nat.zero_add rows.length) ok

end JsProof.Test262.DenseLoop
