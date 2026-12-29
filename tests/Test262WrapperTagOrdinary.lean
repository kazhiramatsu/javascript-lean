import Test262WrapperTag
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.WrapperTag.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := WrapperTag.lexAll s | none
  let c ← WrapperTag.parse ts
  return WrapperTag.check c

theorem install : checked r#"assert.sameValue(typeof Boolean.prototype,"object");assert(Boolean.prototype==0);Boolean.prototype.toString=Object.prototype.toString;assert.sameValue(Boolean.prototype.toString(),"[object Boolean]");"# = some true := by kernel_rfl
theorem erase : checked r#"delete Number.prototype.toString;var reading=new Number(713);assert.sameValue(reading.toString(),"[object Number]");"# = some true := by kernel_rfl
theorem prototype_call : checked r#"var proto=Object.getPrototypeOf(new Boolean(8));var label=Object.prototype.toString.call(proto);assert.sameValue(label,"[object Boolean]");"# = some true := by kernel_rfl
theorem abstract_equal : checked r#"assert(Number.prototype==false);"# = some true := by kernel_rfl
theorem through_parent : checked r#"assert.sameValue(typeof Boolean.prototype,"object");assert(Boolean.prototype==0);delete Boolean.prototype.toString;assert.sameValue(Boolean.prototype.toString(),"[object Boolean]");"# = some true := by kernel_rfl

#print axioms JsProof.Test262.WrapperTag.Ordinary.install
#print axioms JsProof.Test262.WrapperTag.Ordinary.erase
#print axioms JsProof.Test262.WrapperTag.Ordinary.prototype_call
#print axioms JsProof.Test262.WrapperTag.Ordinary.abstract_equal
#print axioms JsProof.Test262.WrapperTag.Ordinary.through_parent

end JsProof.Test262.WrapperTag.Ordinary
