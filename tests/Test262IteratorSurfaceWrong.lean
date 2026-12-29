import Test262IteratorSurface
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorSurface.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := IteratorSurface.lexAll s | none
  let c ← IteratorSurface.parse ts
  return IteratorSurface.check c

theorem wrong_visible : checked r#"const snapshot=Reflect.getOwnPropertyDescriptor(this,"Iterator");assert.sameValue(snapshot.value,Iterator);assert.sameValue(snapshot.enumerable,true);"# = some false := by kernel_rfl
theorem wrong_callability : checked r#"const meta=Reflect.getOwnPropertyDescriptor(Iterator.prototype,"drop");assert.sameValue(typeof meta.value,"object");assert.sameValue(meta.writable,true);"# = some false := by kernel_rfl
theorem wrong_direct : checked r#"assert.sameValue(Iterator.prototype.filter.length,2);const found=Reflect.getOwnPropertyDescriptor(Iterator.prototype.filter,"name");assert.sameValue(found.configurable,true);assert.sameValue(found.value,"filter");"# = some false := by kernel_rfl
theorem wrong_parent : checked r#"class DerivedIterator extends Iterator{}assert.sameValue(new DerivedIterator() instanceof Iterator,false);"# = some false := by kernel_rfl
theorem wrong_error : checked r#"assert.throws(RangeError,()=>new Iterator());"# = some false := by kernel_rfl

#print axioms JsProof.Test262.IteratorSurface.Wrong.wrong_visible
#print axioms JsProof.Test262.IteratorSurface.Wrong.wrong_callability
#print axioms JsProof.Test262.IteratorSurface.Wrong.wrong_direct
#print axioms JsProof.Test262.IteratorSurface.Wrong.wrong_parent
#print axioms JsProof.Test262.IteratorSurface.Wrong.wrong_error

end JsProof.Test262.IteratorSurface.Wrong
