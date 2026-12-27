import Test262BigIntMethod
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BigIntMethod.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem radix_huge_2 : checked r#"assert.sameValue((57896044618658097711785492504343953926634992332820282019728792003957552474289n).toString(2),"1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000111010110111100110100010110001");"# = some true := by kernel_rfl

theorem radix_huge_16 : checked r#"assert.sameValue((57896044618658097711785492504343953926634992332820282019728792003957552474289n).toString(16),"800000000000000000000000000000000000000000000000000000003ade68b1");"# = some true := by kernel_rfl

theorem radix_huge_36 : checked r#"assert.sameValue((57896044618658097711785492504343953926634992332820282019728792003957552474289n).toString(36),"36ukv65j19b11mbvjyfui963v4my01krth19g3r3bk1ozxsrsh");"# = some true := by kernel_rfl

theorem radix_negative : checked r#"assert.sameValue((-255n).toString(16),"-ff");"# = some true := by kernel_rfl

theorem radix_zero : checked r#"assert.sameValue((-0n).toString(32),"0");"# = some true := by kernel_rfl

theorem radix_default : checked r#"assert.sameValue(35n.toString(undefined),"35");"# = some true := by kernel_rfl

theorem radix_fraction : checked r#"assert.sameValue(35n.toString(36.875),"z");"# = some true := by kernel_rfl

theorem radix_binary : checked r#"assert.sameValue((7n).toString(2.9),"111");"# = some true := by kernel_rfl

theorem radix_numeric_string : checked r#"assert.sameValue((130n).toString("  0X10  "),"82");"# = some true := by kernel_rfl

theorem radix_numeric_object : checked r#"assert.sameValue((129n).toString({valueOf:function(){return 16;}}),"81");"# = some true := by kernel_rfl

theorem radix_wrong_upper : checked r#"assert.sameValue(35n.toString(36),"Z");"# = some false := by kernel_rfl

theorem radix_wrong_prefix : checked r#"assert.sameValue((15n).toString(16),"0xf");"# = some false := by kernel_rfl

theorem radix_wrong_rounded : checked r#"assert.sameValue((15n).toString(15.9),"f");"# = some false := by kernel_rfl

end JsProof.Test262.BigIntMethod.Controls

#print axioms JsProof.Test262.BigIntMethod.Controls.radix_huge_2
#print axioms JsProof.Test262.BigIntMethod.Controls.radix_huge_16
#print axioms JsProof.Test262.BigIntMethod.Controls.radix_huge_36
#print axioms JsProof.Test262.BigIntMethod.Controls.radix_negative
#print axioms JsProof.Test262.BigIntMethod.Controls.radix_zero
#print axioms JsProof.Test262.BigIntMethod.Controls.radix_default
#print axioms JsProof.Test262.BigIntMethod.Controls.radix_fraction
#print axioms JsProof.Test262.BigIntMethod.Controls.radix_binary
#print axioms JsProof.Test262.BigIntMethod.Controls.radix_numeric_string
#print axioms JsProof.Test262.BigIntMethod.Controls.radix_numeric_object
#print axioms JsProof.Test262.BigIntMethod.Controls.radix_wrong_upper
#print axioms JsProof.Test262.BigIntMethod.Controls.radix_wrong_prefix
#print axioms JsProof.Test262.BigIntMethod.Controls.radix_wrong_rounded
