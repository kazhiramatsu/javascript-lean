import Test262FunctionNameBinding
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.FunctionNameBinding.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := FunctionNameBinding.lexAll s | none
  let c ← FunctionNameBinding.parse ts
  return FunctionNameBinding.check c

theorem class_explicit : checked r#"var exprs=[['class alias{}',true],];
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
"# = some true := by kernel_rfl
theorem async_arrow : checked r#"var exprs=[['async()=>{}',false],];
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
"# = some true := by kernel_rfl
theorem generator_and_class : checked r#"var exprs=[['function*alias(){}',true],['class{}',false],];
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
"# = some true := by kernel_rfl

#print axioms JsProof.Test262.FunctionNameBinding.Ordinary.class_explicit
#print axioms JsProof.Test262.FunctionNameBinding.Ordinary.async_arrow
#print axioms JsProof.Test262.FunctionNameBinding.Ordinary.generator_and_class

end JsProof.Test262.FunctionNameBinding.Ordinary
