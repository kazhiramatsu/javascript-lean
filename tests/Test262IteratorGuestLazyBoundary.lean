import Test262IteratorGuestLazy
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorGuestLazy.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := IteratorGuestLazy.lexAll s | return false
  return (IteratorGuestLazy.parse ts).isSome

theorem excluded_shadow : admitted r#"const base=$262.createRealm().global.Iterator.prototype;const grid=[['map',n=>n],];for(const [method,arg] of grid){const source=[9,6].values();const arg=base[method].call(source,arg);for(const result of [9,6]){const {done,value}=arg.next();assert.sameValue(done,false);assert.sameValue(Array.isArray(value)?value[1]:value,result);}const {done,value}=arg.next();assert.sameValue(done,true);assert.sameValue(value,undefined);}"# = false := by kernel_rfl
theorem excluded_guest : admitted r#"const base=$262.createRealm().global.Array.prototype;const grid=[['map',n=>n],];for(const [method,arg] of grid){const source=[9,6].values();const copy=base[method].call(source,arg);for(const result of [9,6]){const {done,value}=copy.next();assert.sameValue(done,false);assert.sameValue(Array.isArray(value)?value[1]:value,result);}const {done,value}=copy.next();assert.sameValue(done,true);assert.sameValue(value,undefined);}"# = false := by kernel_rfl
theorem excluded_calls : admitted r#"const base=$262.createRealm().global.Iterator.prototype;const grid=[['map',n=>n],];for(const [method,arg] of grid){const source=[9,6].values();const copy=base[method].call(copy,arg);for(const result of [9,6]){const {done,value}=copy.next();assert.sameValue(done,false);assert.sameValue(Array.isArray(value)?value[1]:value,result);}const {done,value}=copy.next();assert.sameValue(done,true);assert.sameValue(value,undefined);}"# = false := by kernel_rfl
theorem excluded_wrong_arrow : admitted r#"const base=$262.createRealm().global.Iterator.prototype;const grid=[['map',n=>other],];for(const [method,arg] of grid){const source=[9,6].values();const copy=base[method].call(source,arg);for(const result of [9,6]){const {done,value}=copy.next();assert.sameValue(done,false);assert.sameValue(Array.isArray(value)?value[1]:value,result);}const {done,value}=copy.next();assert.sameValue(done,true);assert.sameValue(value,undefined);}"# = false := by kernel_rfl
theorem excluded_object_result : admitted r#"const base=$262.createRealm().global.Iterator.prototype;const grid=[['map',x=>[x]],];for(const [method,arg] of grid){const source=[9,6].values();const copy=base[method].call(source,arg);for(const result of [9,6]){const {done,value}=copy.next();assert.sameValue(done,false);assert.sameValue(Array.isArray(value)?value[1]:value,result);}const {done,value}=copy.next();assert.sameValue(done,true);assert.sameValue(value,undefined);}"# = false := by kernel_rfl
theorem excluded_fallback : admitted r#"const base=$262.createRealm().global.Iterator.prototype;const grid=[['map',n=>n],];for(const [method,arg] of grid){const source=[9,6].values();const copy=base[method].call(source,arg);for(const result of [9,6]){const {done,value}=copy.next();assert.sameValue(done,false);assert.sameValue(Array.isArray(value)?value[0]:value,result);}const {done,value}=copy.next();assert.sameValue(done,true);assert.sameValue(value,undefined);}"# = false := by kernel_rfl
theorem excluded_mixed : admitted r#"const base=$262.createRealm().global.Iterator.prototype;const grid=[['map',n=>n],];for(const [method,arg] of source){const source=[9,6].values();const copy=base[method].call(source,arg);for(const result of [9,6]){const {done,value}=copy.next();assert.sameValue(done,false);assert.sameValue(Array.isArray(value)?value[1]:value,result);}const {done,value}=copy.next();assert.sameValue(done,true);assert.sameValue(value,undefined);}"# = false := by kernel_rfl
theorem excluded_newline : admitted r#"const base=$262.createRealm().global.Iterator.prototype;const grid=[['map',n
=>n],];for(const [method,arg] of grid){const source=[9,6].values();const copy=base[method].call(source,arg);for(const result of [9,6]){const {done,value}=copy.next();assert.sameValue(done,false);assert.sameValue(Array.isArray(value)?value[1]:value,result);}const {done,value}=copy.next();assert.sameValue(done,true);assert.sameValue(value,undefined);}"# = false := by kernel_rfl
theorem excluded_suffix : admitted r#"const base=$262.createRealm().global.Iterator.prototype;const grid=[['map',n=>n],];for(const [method,arg] of grid){const source=[9,6].values();const copy=base[method].call(source,arg);for(const result of [9,6]){const {done,value}=copy.next();assert.sameValue(done,false);assert.sameValue(Array.isArray(value)?value[1]:value,result);}const {done,value}=copy.next();assert.sameValue(done,true);assert.sameValue(value,undefined);}assert.sameValue(1,1);"# = false := by kernel_rfl

#print axioms JsProof.Test262.IteratorGuestLazy.Boundary.excluded_shadow
#print axioms JsProof.Test262.IteratorGuestLazy.Boundary.excluded_guest
#print axioms JsProof.Test262.IteratorGuestLazy.Boundary.excluded_calls
#print axioms JsProof.Test262.IteratorGuestLazy.Boundary.excluded_wrong_arrow
#print axioms JsProof.Test262.IteratorGuestLazy.Boundary.excluded_object_result
#print axioms JsProof.Test262.IteratorGuestLazy.Boundary.excluded_fallback
#print axioms JsProof.Test262.IteratorGuestLazy.Boundary.excluded_mixed
#print axioms JsProof.Test262.IteratorGuestLazy.Boundary.excluded_newline
#print axioms JsProof.Test262.IteratorGuestLazy.Boundary.excluded_suffix

end JsProof.Test262.IteratorGuestLazy.Boundary
