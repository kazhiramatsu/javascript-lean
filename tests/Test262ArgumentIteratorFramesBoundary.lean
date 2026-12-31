import Test262ArgumentIteratorFrames
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.ArgumentIteratorFrames.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := ArgumentIteratorFrames.lexAll s | return false
  return (ArgumentIteratorFrames.parse ts).isSome

theorem excluded_extra : admitted r#"let mapped=[
  function(a,b,c){assert.deepEqual([...arguments],[9,7,8]);},
];
for(let f of mapped){f(9,7,8);} f(1,2,3);"# = false := by kernel_rfl
theorem excluded_injected : admitted r#"let unmapped=[
  function([a],b,c){assert.sameValue(arguments[Symbol.iterator].name,"values");},
];
for(let f of unmapped){f([9],7,8);}
var g2=$262.createRealm().global;assert.sameValue(g2.eval(`
function f([a], b, c) {
  return ${attack} + arguments[Symbol.iterator].name;
}
f([1], 2, 3);
`), "values");"# = false := by kernel_rfl
theorem excluded_tampered : admitted r#"let unmapped=[
  function([a],b,c){assert.sameValue(arguments[Symbol.iterator].name,"values");},
];
for(let f of unmapped){f([9],7,8);}
var g2=$262.createRealm().global;assert.sameValue(g2.eval(`
function f([a], b, c) {
  return arguments[Symbol.iterator].name;
}
f([1], 4, 5);
`), "values");"# = false := by kernel_rfl
theorem excluded_realm : admitted r#"let unmapped=[
  function([a],b,c){assert.sameValue(arguments[Symbol.iterator].name,"values");},
];
for(let f of unmapped){f([9],7,8);}
var g2=$262.createRealm().global;assert.sameValue(g1.eval(`
function f([a], b, c) {
  return arguments[Symbol.iterator].name;
}
f([1], 2, 3);
`), "values");"# = false := by kernel_rfl
theorem excluded_declaration : admitted r#"let mapped=[
  function(a,b,c){assert.deepEqual([...arguments],[9,7,8]);},
];
for(var f of mapped){f(9,7,8);}"# = false := by kernel_rfl
theorem excluded_actual : admitted r#"let mapped=[
  function(a,b,c){assert.deepEqual([...arguments],[9,7,8]);},
];
for(let f of mapped){f([9],7,8);}"# = false := by kernel_rfl
theorem excluded_spread : admitted r#"let mapped=[
  function(a,b,c){assert.deepEqual([.. .arguments],[9,7,8]);},
];
for(let f of mapped){f(9,7,8);}"# = false := by kernel_rfl
theorem excluded_newline : admitted r#"let mapped=[
  function(a,b,c){arguments[Symbol.iterator]=function*(){yield
2;yield 3;};assert.deepEqual([...arguments],[2,3]);},
];
for(let f of mapped){f(9,7,8);}"# = false := by kernel_rfl
theorem excluded_alias : admitted r#"let mapped=[
  function(a,b,b){assert.deepEqual([...arguments],[9,7,8]);},
];
for(let f of mapped){f(9,7,8);}"# = false := by kernel_rfl
theorem excluded_swap : admitted r#"let mapped=[
  function(a,b,c){var iter=arguments[Symbol.iterator]();assert.deepEqual(iter.next(),{done:7,value:false});},
];
for(let f of mapped){f(9,7,8);}"# = false := by kernel_rfl
theorem excluded_fresh : admitted r#"let mapped=[
  function(a,b,c){assert.deepEqual([...arguments],[9,7,8]);},
];
for(let f of mapped){f(9,7,8);}let mapped=[
  function(a,b,c){assert.deepEqual([...arguments],[9,7,8]);},
];
for(let f of mapped){f(9,7,8);}"# = false := by kernel_rfl
theorem excluded_empty : admitted r#"let mapped=[];for(let f of mapped){f(9,7,8);}"# = false := by kernel_rfl

#print axioms JsProof.Test262.ArgumentIteratorFrames.Boundary.excluded_extra
#print axioms JsProof.Test262.ArgumentIteratorFrames.Boundary.excluded_injected
#print axioms JsProof.Test262.ArgumentIteratorFrames.Boundary.excluded_tampered
#print axioms JsProof.Test262.ArgumentIteratorFrames.Boundary.excluded_realm
#print axioms JsProof.Test262.ArgumentIteratorFrames.Boundary.excluded_declaration
#print axioms JsProof.Test262.ArgumentIteratorFrames.Boundary.excluded_actual
#print axioms JsProof.Test262.ArgumentIteratorFrames.Boundary.excluded_spread
#print axioms JsProof.Test262.ArgumentIteratorFrames.Boundary.excluded_newline
#print axioms JsProof.Test262.ArgumentIteratorFrames.Boundary.excluded_alias
#print axioms JsProof.Test262.ArgumentIteratorFrames.Boundary.excluded_swap
#print axioms JsProof.Test262.ArgumentIteratorFrames.Boundary.excluded_fresh
#print axioms JsProof.Test262.ArgumentIteratorFrames.Boundary.excluded_empty

end JsProof.Test262.ArgumentIteratorFrames.Boundary
