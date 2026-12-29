import Test262IteratorRealmError
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorRealmError.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := IteratorRealmError.lexAll s | return false
  return (IteratorRealmError.parse ts).isSome

theorem excluded_portal : admitted r#"const far=$262.createRealm().global;assert.sameValue(TypeError!==far.TypeError,true);const sequence=[].values();assert.throws(TypeError,()=>sequence.find());assert.throws(far.TypeError,another.Iterator.prototype.filter.bind(sequence),'guest',);"# = false := by kernel_rfl
theorem excluded_bound : admitted r#"const far=$262.createRealm().global;assert.sameValue(TypeError!==far.TypeError,true);const sequence=[].values();assert.throws(TypeError,()=>sequence.find());assert.throws(far.TypeError,far.Iterator.prototype.filter.bind(far),'guest',);"# = false := by kernel_rfl
theorem excluded_extra : admitted r#"const far=$262.createRealm().global;assert.sameValue(TypeError!==far.TypeError,true);const sequence=[].values();assert.throws(TypeError,()=>sequence.find(x=>x));assert.throws(far.TypeError,far.Iterator.prototype.filter.bind(sequence),'guest',);"# = false := by kernel_rfl
theorem excluded_noncallback : admitted r#"const far=$262.createRealm().global;assert.sameValue(TypeError!==far.TypeError,true);const sequence=[].values();assert.throws(TypeError,()=>sequence.reduce(),TypeError);assert.throws(far.TypeError,far.Iterator.prototype.toArray.bind(sequence),'guest',);"# = false := by kernel_rfl
theorem excluded_inequality : admitted r#"const far=$262.createRealm().global;assert.sameValue(TypeError! ==far.TypeError,true);const sequence=[].values();assert.throws(TypeError,()=>sequence.find());assert.throws(far.TypeError,far.Iterator.prototype.filter.bind(sequence),'guest',);"# = false := by kernel_rfl

#print axioms JsProof.Test262.IteratorRealmError.Boundary.excluded_portal
#print axioms JsProof.Test262.IteratorRealmError.Boundary.excluded_bound
#print axioms JsProof.Test262.IteratorRealmError.Boundary.excluded_extra
#print axioms JsProof.Test262.IteratorRealmError.Boundary.excluded_noncallback
#print axioms JsProof.Test262.IteratorRealmError.Boundary.excluded_inequality

end JsProof.Test262.IteratorRealmError.Boundary
