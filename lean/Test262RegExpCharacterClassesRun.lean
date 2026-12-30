import Test262RegExpCharacterClassesValidate

/-! The diagnostic message is a string literal plus errors.join(',').
The dot reads and all three tests precede the assertion. Only the
success path avoids the potentially unbounded diagnostic loop. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 1800000

namespace JsProof.Test262.RegExpCharacterClasses
open Objects EscapedClasses
open Values (Text)
open RegExpFold (Alphabet)
open JsProof.RegExp.Property (Block text)


def check (p : Program) :=
  allowed p.input p.escape p.positive && Strings.allowed p.message && decide (p.expected = 0)

def Verified (p : Program) :=
  Validated p.input p.escape p.positive ∧
    ∃ a h, StringPatternValues.Allocated realm [] a h ∧
      Quiet p h modes h ∧ EmptyTest a h ∧ p.expected = 0 ∧
      Text.Representable (p.message ++ []) ∧ p.message ++ [] = p.message

theorem verified (ok : check p = true) : Verified p := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true] at ok
  obtain ⟨⟨yes,msg⟩,size⟩ := ok
  have cert := validated yes
  obtain ⟨a,h,empty⟩ := empty_test
  exact ⟨cert,a,h,empty.1,iterated cert h modes,empty,of_decide_eq_true size,
    by rw [List.append_nil];exact Strings.allowed_iff.mp msg,List.append_nil p.message⟩

end JsProof.Test262.RegExpCharacterClasses
