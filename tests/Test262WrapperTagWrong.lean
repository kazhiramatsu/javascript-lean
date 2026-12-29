import Test262WrapperTag
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.WrapperTag.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := WrapperTag.lexAll s | none
  let c ← WrapperTag.parse ts
  return WrapperTag.check c

theorem false_tag : checked r#"assert.sameValue(typeof Boolean.prototype,"object");assert(Boolean.prototype==0);Boolean.prototype.toString=Object.prototype.toString;assert.sameValue(Boolean.prototype.toString(),"[object Object]");"# = some false := by kernel_rfl
theorem lost_slot : checked r#"delete Number.prototype.toString;var reading=new Number(713);assert.sameValue(reading.toString(),"[object Object]");"# = some false := by kernel_rfl
theorem false_proto : checked r#"var proto=Object.getPrototypeOf(new Boolean(8));var label=Object.prototype.toString.call(proto);assert.sameValue(label,"[object Number]");"# = some false := by kernel_rfl
theorem nonzero : checked r#"assert(Boolean.prototype==1);"# = some false := by kernel_rfl
theorem tag_not_function : checked r#"assert.sameValue(typeof Boolean.prototype,"function");assert(Boolean.prototype==0);Boolean.prototype.toString=Object.prototype.toString;assert.sameValue(Boolean.prototype.toString(),"[object Boolean]");"# = some false := by kernel_rfl

#print axioms JsProof.Test262.WrapperTag.Wrong.false_tag
#print axioms JsProof.Test262.WrapperTag.Wrong.lost_slot
#print axioms JsProof.Test262.WrapperTag.Wrong.false_proto
#print axioms JsProof.Test262.WrapperTag.Wrong.nonzero
#print axioms JsProof.Test262.WrapperTag.Wrong.tag_not_function

end JsProof.Test262.WrapperTag.Wrong
