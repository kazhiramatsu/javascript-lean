import Test262DateDefaultRows
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateDefaultRows.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := DateDefaultRows.lexAll s | return false
  return (DateDefaultRows.parse ts).isSome

theorem excluded_self : admitted r#"function allTests(Date){
var DS=new Date(2010,1,1).toString();
var d2=new Date(2010,1,1);
d2.valueOf=function(){assert.sameValue(arguments.length,0);return 8.5;}
assert.sameValue(d==DS,true);
var d=new Date(2010,1,1);
d.toString=function(){return 8;};
assert.sameValue(d==9,false);

}
allTests(Date);allTests($262.createRealm().global.Date);"# = false := by kernel_rfl
theorem excluded_gt : admitted r#"function allTests(Date){
var DS=new Date(2010,1,1).toString();
var d2=new Date(2010,1,1);
d2.valueOf>function(){assert.sameValue(arguments.length,0);return 8.5;}
assert.sameValue(d2==DS,true);
var d=new Date(2010,1,1);
d.toString=function(){return 8;};
assert.sameValue(d==9,false);

}
allTests(Date);allTests($262.createRealm().global.Date);"# = false := by kernel_rfl
theorem excluded_asi : admitted r#"function allTests(Date){
var DS=new Date(2010,1,1).toString();
var d2=new Date(2010,1,1);
d2.valueOf=function(){assert.sameValue(arguments.length,0);return 8.5;} assert.sameValue(d2==DS,true);
var d=new Date(2010,1,1);
d.toString=function(){return 8;};
assert.sameValue(d==9,false);

}
allTests(Date);allTests($262.createRealm().global.Date);"# = false := by kernel_rfl
theorem excluded_line : admitted r#"function allTests(Date){
var DS=new Date(2010,1,1).toString();
var d2=new Date(2010,1,1);
d2.valueOf=function(){assert.sameValue(arguments.length,0);return/*
*/8.5;}
assert.sameValue(d2==DS,true);
var d=new Date(2010,1,1);
d.toString=function(){return 8;};
assert.sameValue(d==9,false);

}
allTests(Date);allTests($262.createRealm().global.Date);"# = false := by kernel_rfl
theorem excluded_receiver : admitted r#"function allTests(Date){
var DS=new Date(2010,1,1).toString();
function testA(){
var obj={};obj[DS]=4;
var d3=new Date(2010,1,1);
assert.sameValue(d3 in obj,true);
var d=new Date(2010,1,1);
d.toString=function(){return "name";};
assert.sameValue(d3 in {name:8},true);
}
testA();
}
allTests(Date);allTests($262.createRealm().global.Date);"# = false := by kernel_rfl
theorem excluded_early : admitted r#"function allTests(Date){
var DS=new Date(2010,1,1).toString();
function testA(){
var obj={};obj[DS]=4;
var d3=new Date(2010,1,1);
assert.sameValue(d3 in obj,true);
var d=new Date(2010,1,1);
d.toString=function(){return "name";};
assert.sameValue(d in {name:8},true);
}
testA(DS);
}
allTests(Date);allTests($262.createRealm().global.Date);"# = false := by kernel_rfl
theorem excluded_helper : admitted r#"function allTests(Date){
var DS=new Date(2010,1,1).toString();
function testA(){
var obj={};obj[DS]=4;
var d3=new Date(2010,1,1);
assert.sameValue(d3 in obj,true);
var d=new Date(2010,1,1);
d.toString=function(){return "name";};
assert.sameValue(d in {name:8},true);
}
testA();function testA(){
var obj={};obj[DS]=4;
var d3=new Date(2010,1,1);
assert.sameValue(d3 in obj,true);
var d=new Date(2010,1,1);
d.toString=function(){return "name";};
assert.sameValue(d in {name:8},true);
}
testA();
}
allTests(Date);allTests($262.createRealm().global.Date);"# = false := by kernel_rfl
theorem excluded_instance : admitted r#"function allTests(Date){
var DS=new Date(2010,1,1).toString();
var obj = {8:11,9:33};obj[DS]=27;
var d3=new Date(2011,1,1);
d3.valueOf=function(){assert.sameValue(arguments.length,0);return 8.5;}
assert.sameValue(obj[d3],27);
var d2=new Date(2010,1,1);
d2.toString=function(){return 8;};
assert.sameValue(obj[d2],11);
var d=new Date(2010,1,1);
d.toString=function(){return 9;};
assert.sameValue(obj[d],33);

}
allTests(Date);allTests($262.createRealm().global.Date);"# = false := by kernel_rfl
theorem excluded_elsewhere : admitted r#"function allTests(Date){
var DS=new Date(2010,1,1).toString();
var d2=new Date(2010,1,1);
d2.valueOf=function(){assert.sameValue(arguments.length,0);return 8.5;}
assert.sameValue(d2==DS,true);
var d=new Date(2010,1,1);
d.toString=function(){return 8;};
assert.sameValue(d==9,false);

}
allTests(Date);allTests($262.createRealm().global.Object);"# = false := by kernel_rfl
theorem excluded_proto : admitted r#"function allTests(Date){
var DS=new Date(2010,1,1).toString();
function testA(){
var obj={};obj[DS]=4;
var d3=new Date(2010,1,1);
assert.sameValue(d3 in obj,true);
var d=new Date(2010,1,1);
d.toString=function(){return "name";};
assert.sameValue(d in {__proto__:8},true);
}
testA();
}
allTests(Date);allTests($262.createRealm().global.Date);"# = false := by kernel_rfl
theorem excluded_trailing : admitted r#"function allTests(Date){
var DS=new Date(2010,1,1).toString();
var d2=new Date(2010,1,1);
d2.toString=function(){return 8;};
assert.sameValue(d2+4,8+4);
var d2=new Date(2010,1,1);
d2.valueOf=function(){assert.sameValue(arguments.length,0);return 8.5;}
assert.sameValue(d2+2,DS+"2");
var d=new Date(2010,1,1);
d.toString=function(){return 8;};
assert.sameValue(d+d,16);
var d3=new Date(2010,1,1);
assert.sameValue(d3+d3,DS+DS);

}
allTests(Date);allTests($262.createRealm().global.Date);allTests(Date);"# = false := by kernel_rfl

#print axioms JsProof.Test262.DateDefaultRows.Boundary.excluded_self
#print axioms JsProof.Test262.DateDefaultRows.Boundary.excluded_gt
#print axioms JsProof.Test262.DateDefaultRows.Boundary.excluded_asi
#print axioms JsProof.Test262.DateDefaultRows.Boundary.excluded_line
#print axioms JsProof.Test262.DateDefaultRows.Boundary.excluded_receiver
#print axioms JsProof.Test262.DateDefaultRows.Boundary.excluded_early
#print axioms JsProof.Test262.DateDefaultRows.Boundary.excluded_helper
#print axioms JsProof.Test262.DateDefaultRows.Boundary.excluded_instance
#print axioms JsProof.Test262.DateDefaultRows.Boundary.excluded_elsewhere
#print axioms JsProof.Test262.DateDefaultRows.Boundary.excluded_proto
#print axioms JsProof.Test262.DateDefaultRows.Boundary.excluded_trailing

end JsProof.Test262.DateDefaultRows.Boundary
