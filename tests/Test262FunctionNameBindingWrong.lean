import Test262FunctionNameBinding
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.FunctionNameBinding.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := FunctionNameBinding.lexAll s | none
  let c ← FunctionNameBinding.parse ts
  return FunctionNameBinding.check c

theorem wrong_property : checked r#"var exprs=[['async()=>{}',false],];
function testAssignmentProperty(expr,named){
var f=eval(`(function({prop1=${expr}}){return prop1;})`);
assert.sameValue(f({}).name,named?'alias':'wrong');
eval(`var {prop1=${expr}}={};assert.sameValue(prop1.name,named?'alias':'prop1');`);
}
for(var [expr,named] of exprs){testAssignmentProperty(expr,named);}
function testAssignmentElement(expr,named){
var f=eval(`(function([elem1=${expr}]){return elem1;})`);
assert.sameValue(f([]).name,named?'alias':'elem1');
eval(`var [elem1=${expr}]=[];assert.sameValue(elem1.name,named?'alias':'elem1');`);
}
for(var [expr,named] of exprs){testAssignmentElement(expr,named);}
function testSingleNameBinding(expr,named){
var f=eval(`(function(param1=${expr}){return param1;})`);
assert.sameValue(f().name,named?'alias':'param1');
}
for(var [expr,named] of exprs){testSingleNameBinding(expr,named);}
"# = some false := by kernel_rfl
theorem wrong_default : checked r#"var exprs=[['class alias{}',true],];
function testAssignmentProperty(expr,named){
var f=eval(`(function({prop1=${expr}}){return prop1;})`);
assert.sameValue(f({}).name,named?'alias':'prop1');
eval(`var {prop1=${expr}}={};assert.sameValue(prop1.name,named?'alias':'prop1');`);
}
for(var [expr,named] of exprs){testAssignmentProperty(expr,named);}
function testAssignmentElement(expr,named){
var f=eval(`(function([elem1=${expr}]){return elem1;})`);
assert.sameValue(f([]).name,named?'alias':'elem1');
eval(`var [elem1=${expr}]=[];assert.sameValue(elem1.name,named?'alias':'elem1');`);
}
for(var [expr,named] of exprs){testAssignmentElement(expr,named);}
function testSingleNameBinding(expr,named){
var f=eval(`(function(param1=${expr}){return param1;})`);
assert.sameValue(f().name,named?'old':'param1');
}
for(var [expr,named] of exprs){testSingleNameBinding(expr,named);}
"# = some false := by kernel_rfl
theorem false_flag : checked r#"var exprs=[['class alias{}',false],];
function testAssignmentProperty(expr,named){
var f=eval(`(function({prop1=${expr}}){return prop1;})`);
assert.sameValue(f({}).name,named?'alias':'prop1');
eval(`var {prop1=${expr}}={};assert.sameValue(prop1.name,named?'alias':'prop1');`);
}
for(var [expr,named] of exprs){testAssignmentProperty(expr,named);}
function testAssignmentElement(expr,named){
var f=eval(`(function([elem1=${expr}]){return elem1;})`);
assert.sameValue(f([]).name,named?'alias':'elem1');
eval(`var [elem1=${expr}]=[];assert.sameValue(elem1.name,named?'alias':'elem1');`);
}
for(var [expr,named] of exprs){testAssignmentElement(expr,named);}
function testSingleNameBinding(expr,named){
var f=eval(`(function(param1=${expr}){return param1;})`);
assert.sameValue(f().name,named?'alias':'param1');
}
for(var [expr,named] of exprs){testSingleNameBinding(expr,named);}
"# = some false := by kernel_rfl

#print axioms JsProof.Test262.FunctionNameBinding.Wrong.wrong_property
#print axioms JsProof.Test262.FunctionNameBinding.Wrong.wrong_default
#print axioms JsProof.Test262.FunctionNameBinding.Wrong.false_flag

end JsProof.Test262.FunctionNameBinding.Wrong
