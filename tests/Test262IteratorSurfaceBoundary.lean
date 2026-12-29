import Test262IteratorSurface
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorSurface.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := IteratorSurface.lexAll s | return false
  return (IteratorSurface.parse ts).isSome

theorem excluded_alias : admitted r#"assert.sameValue(Iterator.prototype.filter.length,1);const found=Reflect.getOwnPropertyDescriptor(Iterator.prototype.filter,"name");assert.sameValue(found.configurable,true);assert.sameValue(other.value,"filter");"# = false := by kernel_rfl
theorem excluded_lookup : admitted r#"assert.sameValue(Iterator.prototype.filter.length,1);const found=Reflect.getOwnPropertyDescriptor(Iterator.prototype.notAHelper,"name");assert.sameValue(found.configurable,true);assert.sameValue(found.value,"filter");"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"const Iterator=Reflect.getOwnPropertyDescriptor(this,"Iterator");assert.sameValue(Iterator.value,Iterator);assert.sameValue(Iterator.enumerable,false);"# = false := by kernel_rfl
theorem excluded_wrong_class : admitted r#"class DerivedIterator extends Iterator{}assert.sameValue(new Unrelated() instanceof Iterator,true);"# = false := by kernel_rfl
theorem excluded_rest : admitted r#"const meta=Reflect.getOwnPropertyDescriptor(Iterator.prototype,"drop");assert.sameValue(typeof meta.value,"function");assert.sameValue(meta.writable,true);meta.value();"# = false := by kernel_rfl
theorem excluded_arguments_passed : admitted r#"assert.throws(TypeError,()=>new Iterator(1));"# = false := by kernel_rfl

#print axioms JsProof.Test262.IteratorSurface.Boundary.excluded_alias
#print axioms JsProof.Test262.IteratorSurface.Boundary.excluded_lookup
#print axioms JsProof.Test262.IteratorSurface.Boundary.excluded_shadow
#print axioms JsProof.Test262.IteratorSurface.Boundary.excluded_wrong_class
#print axioms JsProof.Test262.IteratorSurface.Boundary.excluded_rest
#print axioms JsProof.Test262.IteratorSurface.Boundary.excluded_arguments_passed

end JsProof.Test262.IteratorSurface.Boundary
