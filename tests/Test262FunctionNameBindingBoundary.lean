import Test262FunctionNameBinding
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.FunctionNameBinding.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := FunctionNameBinding.lexAll s | return false
  return (FunctionNameBinding.parse ts).isSome

theorem excluded_extra : admitted r#"var exprs=[['class alias{}',true],];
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
f();"# = false := by kernel_rfl
theorem excluded_wrong_key : admitted r#"var exprs=[['class alias{}',true],];
function testAssignmentProperty(expr,named){
var f=eval(`(function({prop1=${expr}}){return prop1;})`);
assert.sameValue(f({prop1:1}).name,named?'alias':'prop1');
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
"# = false := by kernel_rfl
theorem excluded_dup : admitted r#"var exprs=[['class alias{}',true],];
function testAssignmentProperty(expr,named){
var f=eval(`(function({prop1=${expr}${expr}}){return prop1;})`);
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
"# = false := by kernel_rfl
theorem excluded_second : admitted r#"var exprs=[['class alias{}',true],];
function testAssignmentProperty(expr,named){
var f;f=eval(`(function({prop1=${expr}}){return prop1;})`);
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
"# = false := by kernel_rfl
theorem excluded_single : admitted r#"const exprs=[['class alias{}',true],];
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
"# = false := by kernel_rfl
theorem excluded_escape : admitted r#"var exprs=[['class \x61lias{}',true],];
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
"# = false := by kernel_rfl

#print axioms JsProof.Test262.FunctionNameBinding.Boundary.excluded_extra
#print axioms JsProof.Test262.FunctionNameBinding.Boundary.excluded_wrong_key
#print axioms JsProof.Test262.FunctionNameBinding.Boundary.excluded_dup
#print axioms JsProof.Test262.FunctionNameBinding.Boundary.excluded_second
#print axioms JsProof.Test262.FunctionNameBinding.Boundary.excluded_single
#print axioms JsProof.Test262.FunctionNameBinding.Boundary.excluded_escape

end JsProof.Test262.FunctionNameBinding.Boundary
