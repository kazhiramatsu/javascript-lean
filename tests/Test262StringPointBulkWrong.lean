import Test262StringPointBulk
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringPointBulk.Wrong

private def checked (s : String) : Option Bool := do
  let .execute c ← line s | none
  return accepts c

theorem wrong_name : checked r#"assert.sameValue(String.fromCodePoint.name,'fromCharCode');"# = some false := by kernel_rfl
theorem wrong_width : checked r#"assert.sameValue(String.fromCodePoint(0x10001),'\uD800\uDC00');"# = some false := by kernel_rfl
theorem wrong_range : checked r#"assert.throws(RangeError,function(){String.fromCodePoint(0x10FFFF);});"# = some false := by kernel_rfl
theorem wrong_addition : checked r#"assert.sameValue(String.fromCodePoint(0x42+1),'B');"# = some false := by kernel_rfl
theorem wrong_enumerable : checked r#"assert.sameValue(String.propertyIsEnumerable('fromCodePoint'),true);"# = some false := by kernel_rfl
theorem wrong_arity : checked r#"assert.sameValue(String.fromCodePoint.length,0);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.StringPointBulk.Wrong.wrong_name
#print axioms JsProof.Test262.StringPointBulk.Wrong.wrong_width
#print axioms JsProof.Test262.StringPointBulk.Wrong.wrong_range
#print axioms JsProof.Test262.StringPointBulk.Wrong.wrong_addition
#print axioms JsProof.Test262.StringPointBulk.Wrong.wrong_enumerable
#print axioms JsProof.Test262.StringPointBulk.Wrong.wrong_arity

end JsProof.Test262.StringPointBulk.Wrong
