import Test262StringDefaultHint
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringDefaultHint.Boundary

private def admitted (s : String) : Bool := (StringDefaultHint.candidate s).isSome

theorem excluded_hint : admitted r#"var x=new String('m');
x.constructor=function(){return 'p';};
assert.sameValue(x=='p',true);"# = false := by kernel_rfl
theorem excluded_hook : admitted r#"var x=new String('m');
x.valueOf=function(){return this;};
assert.sameValue(x=='p',true);"# = false := by kernel_rfl
theorem excluded_ret : admitted r#"var x=new String('m');
x.valueOf=function(){return
'p';};
assert.sameValue(x=='p',true);"# = false := by kernel_rfl
theorem excluded_wrong_call : admitted r#"var x=new String('top');
function testScope()
{
  var x = new String('in');
  x.valueOf = function(){return 'local';};
  assert.sameValue(x+'!','local!');
}
other();
assert.sameValue(x+'!','top!');"# = false := by kernel_rfl
theorem excluded_before : admitted r#"var testScope=new String('top');
function testScope()
{
  var x = new String('in');
  x.valueOf = function(){return 'local';};
  assert.sameValue(x+'!','local!');
}
testScope();
assert.sameValue(x+'!','top!');"# = false := by kernel_rfl
theorem excluded_repeated : admitted r#"var x=new String('top');
function testScope()
{
  var x = new String('in');
  x.valueOf = function(){return 'local';};
  assert.sameValue(x+'!','local!');
}
testScope();
assert.sameValue(x+'!','top!');
testScope();"# = false := by kernel_rfl
theorem excluded_proto : admitted r#"var d = {__proto__: 73, bar: 24};
var x = new String('foo');
x.toString = function(){ return 'bar'; };
assert.sameValue(d[x],24);"# = false := by kernel_rfl
theorem excluded_semicolon : admitted r#"var x = new String('m');
x.toString=function(){return 'different';} assert.sameValue(x+x,'mm');"# = false := by kernel_rfl
theorem excluded_splitArrow : admitted r#"var x=new String('m');
x.valueOf=()=>{return 'p';};
assert.sameValue(x=='p',true);"# = false := by kernel_rfl

#print axioms JsProof.Test262.StringDefaultHint.Boundary.excluded_hint
#print axioms JsProof.Test262.StringDefaultHint.Boundary.excluded_hook
#print axioms JsProof.Test262.StringDefaultHint.Boundary.excluded_ret
#print axioms JsProof.Test262.StringDefaultHint.Boundary.excluded_wrong_call
#print axioms JsProof.Test262.StringDefaultHint.Boundary.excluded_before
#print axioms JsProof.Test262.StringDefaultHint.Boundary.excluded_repeated
#print axioms JsProof.Test262.StringDefaultHint.Boundary.excluded_proto
#print axioms JsProof.Test262.StringDefaultHint.Boundary.excluded_semicolon
#print axioms JsProof.Test262.StringDefaultHint.Boundary.excluded_splitArrow

end JsProof.Test262.StringDefaultHint.Boundary
