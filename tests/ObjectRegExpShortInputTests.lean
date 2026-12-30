import ObjectRegExpShortInput
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Objects.RegExpShortInput.Tests
open RegExpContext (Term Rule)

def simple (t : Term) : Rule := ⟨t,0,false,false,{}⟩
def high : Nat := 2^51

theorem mandatory :
    (simple (leading high none true .dot (unit 65))).search [66,67,65] .negZero = none :=
  misses (part := .dot) (lo := high) (hi := none) (greedy := true) (tail := unit 65)
    rfl (dotConsumes _ _) (by intro a h;cases h) (by decide) _

theorem bounded :
    (simple (leading high (some high) false (unit 65) .dot)).search [65] .posZero = none :=
  misses (lo := high) (hi := some high) (greedy := false) (tail := .dot)
    rfl (unitConsumes 65 _ _) (by intro a h;cases h;exact Nat.le_refl _) (by decide) _

theorem nullable : ((simple (leading 2 none true (.basic .empty) (.basic .empty))).search
    [] .posZero).isSome = true := by kernel_rfl

theorem equal_length :
    ((simple (leading 2 (some 2) true .dot (.basic .empty))).search
      [65,66] .posZero).isSome = true := by kernel_rfl

theorem shorter_tail :
    (simple (leading 2 none false .dot (.basic .empty))).search [65] .posZero = none :=
  by kernel_rfl

theorem wrapped (p : Term) :
    (simple (frame p)).search [] .posZero = none := framed (middle := p) rfl _

theorem top_choice :
    ((simple (.alt (frame .dot) (.basic .empty))).search [] .posZero).isSome = true :=
  by kernel_rfl

theorem optional_slash :
    ((simple (.times 0 none true (unit 47))).search [] .posZero).isSome = true :=
  by kernel_rfl

#print axioms JsProof.Objects.RegExpShortInput.Tests.mandatory
#print axioms JsProof.Objects.RegExpShortInput.Tests.bounded
#print axioms JsProof.Objects.RegExpShortInput.Tests.nullable
#print axioms JsProof.Objects.RegExpShortInput.Tests.equal_length
#print axioms JsProof.Objects.RegExpShortInput.Tests.shorter_tail
#print axioms JsProof.Objects.RegExpShortInput.Tests.wrapped
#print axioms JsProof.Objects.RegExpShortInput.Tests.top_choice
#print axioms JsProof.Objects.RegExpShortInput.Tests.optional_slash

end JsProof.Objects.RegExpShortInput.Tests
