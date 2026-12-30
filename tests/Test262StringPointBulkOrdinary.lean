import Test262StringPointBulk
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringPointBulk.Ordinary

private def checked (s : String) : Option Bool := do
  let .execute c ← line s | none
  return accepts c

theorem units : checked r#"assert.sameValue(String.fromCodePoint(0x21,0x10000,0xD800),'!\uD800\uDC00\uD800');"# = some true := by kernel_rfl
theorem nullish : checked r#"assert.sameValue(String.fromCodePoint(null,false,1),'\0\0\x01');"# = some true := by kernel_rfl
theorem range : checked r#"assert.throws(RangeError,function(){String.fromCodePoint(0x110000);});"# = some true := by kernel_rfl
theorem object_input : checked r#"assert.throws(RangeError,function(){String.fromCodePoint(65,{});});"# = some true := by kernel_rfl
theorem tiny : checked r#"assert.throws(RangeError,function(){String.fromCodePoint(4e-4);});"# = some true := by kernel_rfl
theorem negative_zero : checked r#"assert.sameValue(String.fromCodePoint(-0,0x5A),'\0Z');"# = some true := by kernel_rfl

#print axioms JsProof.Test262.StringPointBulk.Ordinary.units
#print axioms JsProof.Test262.StringPointBulk.Ordinary.nullish
#print axioms JsProof.Test262.StringPointBulk.Ordinary.range
#print axioms JsProof.Test262.StringPointBulk.Ordinary.object_input
#print axioms JsProof.Test262.StringPointBulk.Ordinary.tiny
#print axioms JsProof.Test262.StringPointBulk.Ordinary.negative_zero

end JsProof.Test262.StringPointBulk.Ordinary
