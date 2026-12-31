import Test262DateDefaultRows
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateDefaultRows.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := DateDefaultRows.lexAll s | none
  let c ← DateDefaultRows.parse ts
  return DateDefaultRows.check c

theorem equal_both : checked r#"function allTests(Date){
var DS=new Date(2010,1,1).toString();
var d2=new Date(2010,1,1);
d2.valueOf=function(){assert.sameValue(arguments.length,0);return 8.5;}
assert.sameValue(d2==DS,true);
var d=new Date(2010,1,1);
d.toString=function(){return 8;};
assert.sameValue(d==9,false);

}
allTests(Date);allTests($262.createRealm().global.Date);"# = some true := by kernel_rfl
theorem sum_kinds : checked r#"function allTests(Date){
var DS=new Date(2010,1,1).toString();
function testPair(){var d2=new Date(2010,1,1);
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
}testPair();
}
allTests(Date);allTests($262.createRealm().global.Date);"# = some true := by kernel_rfl
theorem access : checked r#"function allTests(Date){
var DS=new Date(2010,1,1).toString();
var obj = {8:11,9:33};obj[DS]=27;
var d3=new Date(2010,1,1);
d3.valueOf=function(){assert.sameValue(arguments.length,0);return 8.5;}
assert.sameValue(obj[d3],27);
var d2=new Date(2010,1,1);
d2.toString=function(){return 8;};
assert.sameValue(obj[d2],11);
var d=new Date(2010,1,1);
d.toString=function(){return 9;};
assert.sameValue(obj[d],33);

}
allTests(Date);allTests($262.createRealm().global.Date);"# = some true := by kernel_rfl
theorem membership : checked r#"function allTests(Date){
var DS=new Date(2010,1,1).toString();
function testA(){
var obj={};obj[DS]=4;
var d3=new Date(2010,1,1);
assert.sameValue(d3 in obj,true);
var d=new Date(2010,1,1);
d.toString=function(){return "name";};
assert.sameValue(d in {name:8},true);
}
testA();
}
allTests(Date);allTests($262.createRealm().global.Date);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.DateDefaultRows.Ordinary.equal_both
#print axioms JsProof.Test262.DateDefaultRows.Ordinary.sum_kinds
#print axioms JsProof.Test262.DateDefaultRows.Ordinary.access
#print axioms JsProof.Test262.DateDefaultRows.Ordinary.membership

end JsProof.Test262.DateDefaultRows.Ordinary
