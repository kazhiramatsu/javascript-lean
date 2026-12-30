import Test262StringDefaultHint
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringDefaultHint.Ordinary

private def checked (s : String) : Option Bool := StringDefaultHint.candidate s

theorem eq_ok : checked r#"var x=new String('m');
x.valueOf=function(){return 'p';};
assert.sameValue(x=='p',true);"# = some true := by kernel_rfl
theorem plus_ok : checked r#"var x = new String('m');
x.toString=function(){return 'different';}
assert.sameValue(x+x,'mm');"# = some true := by kernel_rfl
theorem obj_ok : checked r#"var d = {foo: 73, bar: 24};
var x = new String('foo');
x.toString = function(){ return 'bar'; };
assert.sameValue(d[x],24);"# = some true := by kernel_rfl
theorem found_ok : checked r#"var x=new String();
var y=new String('b');
x.toString=function(){return 'a';};
assert.sameValue(x in {a: 3},true);"# = some true := by kernel_rfl
theorem scope_ok : checked r#"var x=new String('top');
function testScope()
{
  var x = new String('in');
  x.valueOf = function(){return 'local';};
  assert.sameValue(x+'!','local!');
}
testScope();
assert.sameValue(x+'!','top!');"# = some true := by kernel_rfl

#print axioms JsProof.Test262.StringDefaultHint.Ordinary.eq_ok
#print axioms JsProof.Test262.StringDefaultHint.Ordinary.plus_ok
#print axioms JsProof.Test262.StringDefaultHint.Ordinary.obj_ok
#print axioms JsProof.Test262.StringDefaultHint.Ordinary.found_ok
#print axioms JsProof.Test262.StringDefaultHint.Ordinary.scope_ok

end JsProof.Test262.StringDefaultHint.Ordinary
