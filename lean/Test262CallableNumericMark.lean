import Test262NumericText

/-! Both an ordinary anonymous function expression and NativeFunction
contain U+0028. It survives numeric whitespace trimming. No number
syntax, including a radix integer or signed exponent, can consume it. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.CallableNumeric
open Values (Text)
open NumericText

abbrev Marked (s : Text) := 40 ∈ s

theorem strip (mark : Marked s) : Marked (s.dropWhile space) := by
  induction s with
  | nil => cases mark
  | cons c cs ih =>
    cases mark with
    | head => rw [List.dropWhile_cons]; exact List.Mem.head _
    | tail _ rest =>
      rw [List.dropWhile_cons]
      split
      next => exact ih rest
      next => exact List.Mem.tail _ rest

theorem trimmed (mark : Marked s) : Marked (trim s) :=
  List.mem_reverse.mpr (strip (List.mem_reverse.mpr (strip mark)))

theorem not_digit (base : Nat) : NumericText.digit base 40 = none := by
  change (if base < base then some base else none) = none
  rw [ite_eq_right (Nat.lt_irrefl _)]

theorem remains (mark : Marked s) (base v count : Nat) : Marked (scan base v count s).rest := by
  induction s generalizing v count with
  | nil => cases mark
  | cons c cs ih =>
    cases mark with
    | head => rw [scan,not_digit]; exact List.Mem.head _
    | tail _ rest =>
      rw [scan]
      split
      next => exact List.Mem.tail _ rest
      next => exact ih rest _ _

theorem nonempty (mark : Marked s) : s.isEmpty = false := by
  cases s with
  | nil => cases mark
  | cons => rfl

theorem unsigned (mark : Marked s) : Marked (sign s).2 := by
  cases s with
  | nil => cases mark
  | cons c cs =>
    by_cases plus : c = 43
    · subst c;cases mark with | tail _ h => exact h
    by_cases minus : c = 45
    · subst c;cases mark with | tail _ h => exact h
    rw [sign.eq_3 _ (fun _ eq => plus (List.cons.inj eq).1)
      (fun _ eq => minus (List.cons.inj eq).1)]
    exact mark

theorem radix_rejected (mark : Marked s) (base : Nat) : integer base s = none := by
  have miss := nonempty (remains mark base 0 0)
  unfold integer
  simp only [miss,Bool.and_false]
  rfl

end JsProof.Test262.CallableNumeric
