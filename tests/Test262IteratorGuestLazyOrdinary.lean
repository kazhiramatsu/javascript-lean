import Test262IteratorGuestLazy
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorGuestLazy.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := IteratorGuestLazy.lexAll s | none
  let c ← IteratorGuestLazy.parse ts
  return IteratorGuestLazy.check c

theorem mapped : checked r#"const base=$262.createRealm().global.Iterator.prototype;const grid=[['map',n=>n],];for(const [method,arg] of grid){const source=[9].values();const copy=base[method].call(source,arg);for(const result of [9]){const {done,value}=copy.next();assert.sameValue(done,false);assert.sameValue(Array.isArray(value)?value[1]:value,result);}const {done,value}=copy.next();assert.sameValue(done,true);assert.sameValue(value,undefined);}"# = some true := by kernel_rfl
theorem wrapped : checked r#"const base=$262.createRealm().global.Iterator.prototype;const grid=[['flatMap',elem=>[elem]],];for(const [method,arg] of grid){const source=[4].values();const copy=base[method].call(source,arg);for(const result of [4]){const {done,value}=copy.next();assert.sameValue(done,false);assert.sameValue(Array.isArray(value)?value[1]:value,result);}const {done,value}=copy.next();assert.sameValue(done,true);assert.sameValue(value,undefined);}"# = some true := by kernel_rfl
theorem prefix_only : checked r#"const base=$262.createRealm().global.Iterator.prototype;const grid=[['take',0],];for(const [method,arg] of grid){const source=[4].values();const copy=base[method].call(source,arg);for(const result of []){const {done,value}=copy.next();assert.sameValue(done,false);assert.sameValue(Array.isArray(value)?value[1]:value,result);}const {done,value}=copy.next();assert.sameValue(done,true);assert.sameValue(value,undefined);}"# = some true := by kernel_rfl
theorem filtered : checked r#"const base=$262.createRealm().global.Iterator.prototype;const grid=[['filter',q=>q],];for(const [method,arg] of grid){const source=[0].values();const copy=base[method].call(source,arg);for(const result of []){const {done,value}=copy.next();assert.sameValue(done,false);assert.sameValue(Array.isArray(value)?value[1]:value,result);}const {done,value}=copy.next();assert.sameValue(done,true);assert.sameValue(value,undefined);}"# = some true := by kernel_rfl
theorem drop_one : checked r#"const base=$262.createRealm().global.Iterator.prototype;const grid=[['drop',1],];for(const [method,arg] of grid){const source=[5].values();const copy=base[method].call(source,arg);for(const result of []){const {done,value}=copy.next();assert.sameValue(done,false);assert.sameValue(Array.isArray(value)?value[1]:value,result);}const {done,value}=copy.next();assert.sameValue(done,true);assert.sameValue(value,undefined);}"# = some true := by kernel_rfl

#print axioms JsProof.Test262.IteratorGuestLazy.Ordinary.mapped
#print axioms JsProof.Test262.IteratorGuestLazy.Ordinary.wrapped
#print axioms JsProof.Test262.IteratorGuestLazy.Ordinary.prefix_only
#print axioms JsProof.Test262.IteratorGuestLazy.Ordinary.filtered
#print axioms JsProof.Test262.IteratorGuestLazy.Ordinary.drop_one

end JsProof.Test262.IteratorGuestLazy.Ordinary
