import Test262ArgumentIteratorFrames
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.ArgumentIteratorFrames.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := ArgumentIteratorFrames.lexAll s | none
  let c ← ArgumentIteratorFrames.parse ts
  return ArgumentIteratorFrames.check c

theorem alias : checked r#"let mapped=[
  function(a,b,c){b=5;assert.deepEqual([...arguments],[9,5,8]);},
];
for(let f of mapped){f(9,7,8);}"# = some true := by kernel_rfl
theorem detached : checked r#"let unmapped=[
  function([a],b,c){b=5;assert.deepEqual([...arguments],[[9],7,8]);},
];
for(let f of unmapped){f([9],7,8);}"# = some true := by kernel_rfl
theorem drain : checked r#"let unmapped=[
  function([a],b,c){var iter=arguments[Symbol.iterator]();assert.deepEqual(iter.next(),{value:[9],done:false});assert.deepEqual(iter.next(),{value:7,done:false});assert.deepEqual(iter.next(),{value:8,done:false});assert.deepEqual(iter.next(),{value:undefined,done:true});},
];
for(let f of unmapped){f([9],7,8);}"# = some true := by kernel_rfl
theorem grown : checked r#"let mapped=[
  function(a,b,c){arguments.length=4;assert.deepEqual([...arguments],[9,7,8,undefined]);},
];
for(let f of mapped){f(9,7,8);}"# = some true := by kernel_rfl
theorem hidden : checked r#"let mapped=[
  function(a,b,c){arguments[9]=33;assert.deepEqual([...arguments],[9,7,8]);},
];
for(let f of mapped){f(9,7,8);}"# = some true := by kernel_rfl
theorem new_method : checked r#"let unmapped=[
  function([a],b,c){arguments[Symbol.iterator]=function*(){yield 2;yield 3;};assert.deepEqual([...arguments],[2,3]);},
];
for(let f of unmapped){f([9],7,8);}"# = some true := by kernel_rfl
theorem removed : checked r#"let mapped=[
  function(a,b,c){assert.sameValue(Symbol.iterator in arguments,true);delete arguments[Symbol.iterator];assert.sameValue(Symbol.iterator in arguments,false);},
];
for(let f of mapped){f(9,7,8);}"# = some true := by kernel_rfl
theorem descriptor : checked r#"let unmapped=[
  function([a],b,c){var desc=Object.getOwnPropertyDescriptor(arguments,Symbol.iterator);assert.sameValue("value" in desc,true);assert.sameValue(desc.value,Array.prototype[Symbol.iterator]);assert.sameValue(desc.writable,true);assert.sameValue(desc.enumerable,false);assert.sameValue(desc.configurable,true);},
];
for(let f of unmapped){f([9],7,8);}"# = some true := by kernel_rfl
theorem reconfigured : checked r#"let mapped=[
  function(a,b,c){Object.defineProperty(arguments,Symbol.iterator,{value:2,writable:false,enumerable:true,configurable:true});delete arguments[Symbol.iterator];assert.sameValue(Symbol.iterator in arguments,false);},
];
for(let f of mapped){f(9,7,8);}"# = some true := by kernel_rfl

#print axioms JsProof.Test262.ArgumentIteratorFrames.Ordinary.alias
#print axioms JsProof.Test262.ArgumentIteratorFrames.Ordinary.detached
#print axioms JsProof.Test262.ArgumentIteratorFrames.Ordinary.drain
#print axioms JsProof.Test262.ArgumentIteratorFrames.Ordinary.grown
#print axioms JsProof.Test262.ArgumentIteratorFrames.Ordinary.hidden
#print axioms JsProof.Test262.ArgumentIteratorFrames.Ordinary.new_method
#print axioms JsProof.Test262.ArgumentIteratorFrames.Ordinary.removed
#print axioms JsProof.Test262.ArgumentIteratorFrames.Ordinary.descriptor
#print axioms JsProof.Test262.ArgumentIteratorFrames.Ordinary.reconfigured

end JsProof.Test262.ArgumentIteratorFrames.Ordinary
