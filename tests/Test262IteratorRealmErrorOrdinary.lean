import Test262IteratorRealmError
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorRealmError.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := IteratorRealmError.lexAll s | none
  let c ← IteratorRealmError.parse ts
  return IteratorRealmError.check c

theorem mixed_guest : checked r#"const far=$262.createRealm().global;assert.sameValue(TypeError!==far.TypeError,true);const sequence=[].values();assert.throws(TypeError,()=>sequence.find());assert.throws(far.TypeError,far.Iterator.prototype.filter.bind(sequence),'guest',);"# = some true := by kernel_rfl
theorem reducer : checked r#"const far=$262.createRealm().global;assert.sameValue(TypeError!==far.TypeError,true);const sequence=[].values();assert.throws(TypeError,()=>sequence.reduce(),TypeError);assert.throws(far.TypeError,far.Iterator.prototype.some.bind(sequence),'guest',);"# = some true := by kernel_rfl
theorem mapper : checked r#"const far=$262.createRealm().global;assert.sameValue(TypeError!==far.TypeError,true);const sequence=[].values();assert.throws(TypeError,()=>sequence.every());assert.throws(far.TypeError,far.Iterator.prototype.map.bind(sequence),'guest',);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.IteratorRealmError.Ordinary.mixed_guest
#print axioms JsProof.Test262.IteratorRealmError.Ordinary.reducer
#print axioms JsProof.Test262.IteratorRealmError.Ordinary.mapper

end JsProof.Test262.IteratorRealmError.Ordinary
