import Test262IteratorSurface
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorSurface.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := IteratorSurface.lexAll s | none
  let c ← IteratorSurface.parse ts
  return IteratorSurface.check c

theorem direct_name : checked r#"assert.sameValue(Iterator.prototype.filter.length,1);const found=Reflect.getOwnPropertyDescriptor(Iterator.prototype.filter,"name");assert.sameValue(found.configurable,true);assert.sameValue(found.value,"filter");"# = some true := by kernel_rfl
theorem entry_slot : checked r#"const meta=Reflect.getOwnPropertyDescriptor(Iterator.prototype,"drop");assert.sameValue(typeof meta.value,"function");assert.sameValue(meta.writable,true);"# = some true := by kernel_rfl
theorem global_link : checked r#"const snapshot=Reflect.getOwnPropertyDescriptor(this,"Iterator");assert.sameValue(snapshot.value,Iterator);assert.sameValue(snapshot.enumerable,false);"# = some true := by kernel_rfl
theorem derived_link : checked r#"class DerivedIterator extends Iterator{}assert.sameValue(new DerivedIterator() instanceof Iterator,true);"# = some true := by kernel_rfl
theorem abstract_call : checked r#"assert.throws(TypeError,()=>Iterator(),"requires a new target");"# = some true := by kernel_rfl

#print axioms JsProof.Test262.IteratorSurface.Ordinary.direct_name
#print axioms JsProof.Test262.IteratorSurface.Ordinary.entry_slot
#print axioms JsProof.Test262.IteratorSurface.Ordinary.global_link
#print axioms JsProof.Test262.IteratorSurface.Ordinary.derived_link
#print axioms JsProof.Test262.IteratorSurface.Ordinary.abstract_call

end JsProof.Test262.IteratorSurface.Ordinary
