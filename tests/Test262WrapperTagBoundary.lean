import Test262WrapperTag
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.WrapperTag.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := WrapperTag.lexAll s | return false
  return (WrapperTag.parse ts).isSome

theorem excluded_custom_instance : admitted r#"delete Number.prototype.toString;var reading=new Boolean(713);assert.sameValue(reading.toString(),"[object Number]");"# = false := by kernel_rfl
theorem excluded_wrong_slot : admitted r#"assert.sameValue(typeof Boolean.prototype,"object");assert(Boolean.prototype==0);Boolean.prototype.toString=Number.prototype.toString;assert.sameValue(Boolean.prototype.toString(),"[object Boolean]");"# = false := by kernel_rfl
theorem excluded_sibling : admitted r#"assert.sameValue(typeof Boolean.prototype,"object");assert(Boolean.prototype==0);Boolean.prototype.toString=Object.prototype.toString;assert.sameValue(Number.prototype.toString(),"[object Boolean]");"# = false := by kernel_rfl
theorem excluded_strict : admitted r#"assert.sameValue(typeof Boolean.prototype,"object");assert(Boolean.prototype===0);Boolean.prototype.toString=Object.prototype.toString;assert.sameValue(Boolean.prototype.toString(),"[object Boolean]");"# = false := by kernel_rfl
theorem excluded_double : admitted r#"delete Number.prototype.toString;var reading=new Number(713);assert.sameValue(reading.toString(),"[object Number]");delete Number.prototype.toString;var reading=new Number(713);assert.sameValue(reading.toString(),"[object Number]");"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"var proto=Object.getPrototypeOf(new Boolean(8));var assert=Object.prototype.toString.call(proto);assert.sameValue(assert,"[object Boolean]");"# = false := by kernel_rfl
theorem excluded_lost_receiver : admitted r#"var proto=Object.getPrototypeOf(new Boolean(8));var label=Object.prototype.toString.call();assert.sameValue(label,"[object Boolean]");"# = false := by kernel_rfl
theorem excluded_accessor : admitted r#"var proto=Object.getPrototypeOf(new Boolean({}));var label=Object.prototype.toString.call(proto);assert.sameValue(label,"[object Boolean]");"# = false := by kernel_rfl

#print axioms JsProof.Test262.WrapperTag.Boundary.excluded_custom_instance
#print axioms JsProof.Test262.WrapperTag.Boundary.excluded_wrong_slot
#print axioms JsProof.Test262.WrapperTag.Boundary.excluded_sibling
#print axioms JsProof.Test262.WrapperTag.Boundary.excluded_strict
#print axioms JsProof.Test262.WrapperTag.Boundary.excluded_double
#print axioms JsProof.Test262.WrapperTag.Boundary.excluded_shadow
#print axioms JsProof.Test262.WrapperTag.Boundary.excluded_lost_receiver
#print axioms JsProof.Test262.WrapperTag.Boundary.excluded_accessor

end JsProof.Test262.WrapperTag.Boundary
