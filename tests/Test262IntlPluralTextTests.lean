import Test262IntlPluralText

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
namespace JsProof.Test262.IntlPluralText.Tests
open Values Objects
open Intl.Options (ascii)

example (h : Minimal 8 2 k) (s : Spells 8 2 v k e) : ∃ d : Nat, e = .ofNat d ∧ v * 2^d = 8 :=
  exact_radix (b:=.binary) (by decide) (guarded (by kernel_rfl) (by decide)) s h
example : UniqueRadix .hex 999999 := unique (by decide) (by kernel_rfl) _
example : row (2^20) = false := by kernel_rfl
example : row 1000000 = true := by kernel_rfl
example : Form.string 255 (.marked .hex true) = ascii "0Xff" := by kernel_rfl
example : valid 9 (ascii "0b1001") = true := by kernel_rfl
example : valid 9 (ascii "0B0110") = false := by kernel_rfl
example : valid 17 (ascii "0x11x") = false := by kernel_rfl
example : valid 17 (ascii "0x1_1") = false := by kernel_rfl
example : valid 17 (ascii "0O21") = true := by kernel_rfl
example : Exact [65279,48,79,50,49,65279] 17 :=
  exact_space (s:=ascii "0O21") (w:=65279) (by kernel_rfl) (by decide) true true
example : supported (some [0x2028,0x2029,0x3000,0xFEFF]) = true := by kernel_rfl
example : supported (some [0x0085]) = false := by kernel_rfl
example : supported (some []) = false := by kernel_rfl
example : (lexAll "`0X${number.toString(8)}`").toOption.isSome = false := by kernel_rfl
example : (lexAll "`0o${number.toString(8)}`").toOption.isSome = true := by kernel_rfl
example : (lexAll "`0x${Number(number).toString(16)}`").toOption.isSome = false := by kernel_rfl

end JsProof.Test262.IntlPluralText.Tests

#print axioms JsProof.Test262.IntlPluralText.passBoth
#print axioms JsProof.Test262.IntlPluralText.verified
