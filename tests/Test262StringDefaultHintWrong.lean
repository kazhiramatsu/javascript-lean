import Test262StringDefaultHint
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringDefaultHint.Wrong

private def checked (s : String) : Option Bool := StringDefaultHint.candidate s

theorem default_error : checked r#"var x=new String('m');
x.valueOf=function(){return 'p';};
assert.sameValue(x=='m',true);"# = some false := by kernel_rfl
theorem add_error : checked r#"var x = new String('m');
x.toString=function(){return 'different';}
assert.sameValue(x+x,'differentdifferent');"# = some false := by kernel_rfl
theorem hint_error : checked r#"var d = {foo: 73, bar: 24};
var x = new String('foo');
x.toString = function(){ return 'bar'; };
assert.sameValue(d[x],73);"# = some false := by kernel_rfl
theorem membership_error : checked r#"var x=new String();
var y=new String('b');
x.toString=function(){return 'a';};
assert.sameValue(x in {a: 3},false);"# = some false := by kernel_rfl
theorem restore_error : checked r#"var x=new String('top');
function testScope()
{
  var x = new String('in');
  x.valueOf = function(){return 'local';};
  assert.sameValue(x+'!','local!');
}
testScope();
assert.sameValue(x+'!','local!');"# = some false := by kernel_rfl

#print axioms JsProof.Test262.StringDefaultHint.Wrong.default_error
#print axioms JsProof.Test262.StringDefaultHint.Wrong.add_error
#print axioms JsProof.Test262.StringDefaultHint.Wrong.hint_error
#print axioms JsProof.Test262.StringDefaultHint.Wrong.membership_error
#print axioms JsProof.Test262.StringDefaultHint.Wrong.restore_error

end JsProof.Test262.StringDefaultHint.Wrong
