import Test262ArgumentIteratorFrames
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.ArgumentIteratorFrames.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := ArgumentIteratorFrames.lexAll s | none
  let c ← ArgumentIteratorFrames.parse ts
  return ArgumentIteratorFrames.check c

theorem alias_wrong : checked r#"let mapped=[
  function(a,b,c){b=5;assert.deepEqual([...arguments],[9,7,8]);},
];
for(let f of mapped){f(9,7,8);}"# = some false := by kernel_rfl
theorem unmapped_wrong : checked r#"let unmapped=[
  function([a],b,c){b=5;assert.deepEqual([...arguments],[[9],5,8]);},
];
for(let f of unmapped){f([9],7,8);}"# = some false := by kernel_rfl
theorem done_wrong : checked r#"let mapped=[
  function(a,b,c){var iter=arguments[Symbol.iterator]();assert.deepEqual(iter.next(),{value:9,done:true});},
];
for(let f of mapped){f(9,7,8);}"# = some false := by kernel_rfl
theorem extra_wrong : checked r#"let mapped=[
  function(a,b,c){arguments[4]=3;assert.deepEqual([...arguments],[9,7,8,undefined,3]);},
];
for(let f of mapped){f(9,7,8);}"# = some false := by kernel_rfl
theorem method_wrong : checked r#"let unmapped=[
  function([a],b,c){arguments[Symbol.iterator]=function*(){yield 2;yield 3;};assert.deepEqual([...arguments],[3,2]);},
];
for(let f of unmapped){f([9],7,8);}"# = some false := by kernel_rfl
theorem enumerable_wrong : checked r#"let mapped=[
  function(a,b,c){var desc=Object.getOwnPropertyDescriptor(arguments,Symbol.iterator);assert.sameValue("value" in desc,true);assert.sameValue(desc.value,Array.prototype[Symbol.iterator]);assert.sameValue(desc.writable,true);assert.sameValue(desc.enumerable,true);assert.sameValue(desc.configurable,true);},
];
for(let f of mapped){f(9,7,8);}"# = some false := by kernel_rfl
theorem absent_wrong : checked r#"let mapped=[
  function(a,b,c){delete arguments[Symbol.iterator];assert.sameValue(Symbol.iterator in arguments,true);},
];
for(let f of mapped){f(9,7,8);}"# = some false := by kernel_rfl

#print axioms JsProof.Test262.ArgumentIteratorFrames.Wrong.alias_wrong
#print axioms JsProof.Test262.ArgumentIteratorFrames.Wrong.unmapped_wrong
#print axioms JsProof.Test262.ArgumentIteratorFrames.Wrong.done_wrong
#print axioms JsProof.Test262.ArgumentIteratorFrames.Wrong.extra_wrong
#print axioms JsProof.Test262.ArgumentIteratorFrames.Wrong.method_wrong
#print axioms JsProof.Test262.ArgumentIteratorFrames.Wrong.enumerable_wrong
#print axioms JsProof.Test262.ArgumentIteratorFrames.Wrong.absent_wrong

end JsProof.Test262.ArgumentIteratorFrames.Wrong
