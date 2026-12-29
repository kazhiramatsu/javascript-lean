import Test262IteratorRealmError
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorRealmError.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := IteratorRealmError.lexAll s | none
  let c ← IteratorRealmError.parse ts
  return IteratorRealmError.check c

theorem guest_as_local : checked r#"const far=$262.createRealm().global;assert.sameValue(TypeError!==far.TypeError,true);const sequence=[].values();assert.throws(TypeError,()=>sequence.find());assert.throws(TypeError,far.Iterator.prototype.filter.bind(sequence),'guest',);"# = some false := by kernel_rfl
theorem local_as_guest : checked r#"const far=$262.createRealm().global;assert.sameValue(TypeError!==far.TypeError,true);const sequence=[].values();assert.throws(far.TypeError,()=>sequence.reduce(),TypeError);assert.throws(far.TypeError,far.Iterator.prototype.some.bind(sequence),'guest',);"# = some false := by kernel_rfl
theorem collapsed : checked r#"const far=$262.createRealm().global;assert.sameValue(TypeError!==far.TypeError,false);const sequence=[].values();assert.throws(TypeError,()=>sequence.find());assert.throws(far.TypeError,far.Iterator.prototype.filter.bind(sequence),'guest',);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.IteratorRealmError.Wrong.guest_as_local
#print axioms JsProof.Test262.IteratorRealmError.Wrong.local_as_guest
#print axioms JsProof.Test262.IteratorRealmError.Wrong.collapsed

end JsProof.Test262.IteratorRealmError.Wrong
