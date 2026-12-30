import Test262StringPointApply
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringPointApply.Wrong

private def checked (s : String) : Option Bool := do
  let item ← StringPointApply.line s
  return StringPointApply.check [item]

theorem units : checked r#"assert.sameValue("\ud835\udc00".codePointAt(0),0xD835);"# = some false := by kernel_rfl
theorem index : checked r#"assert.sameValue(String.prototype.codePointAt.apply(234,[1]),0x32);"# = some false := by kernel_rfl
theorem empty : checked r#"assert.sameValue("".codePointAt(-1),0);"# = some false := by kernel_rfl
theorem wrong_throw : checked r#"assert.throws(TypeError,function(){String.prototype.codePointAt.call(99,1);});"# = some false := by kernel_rfl

#print axioms JsProof.Test262.StringPointApply.Wrong.units
#print axioms JsProof.Test262.StringPointApply.Wrong.index
#print axioms JsProof.Test262.StringPointApply.Wrong.empty
#print axioms JsProof.Test262.StringPointApply.Wrong.wrong_throw

end JsProof.Test262.StringPointApply.Wrong
