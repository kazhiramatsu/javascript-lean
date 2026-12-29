import Test262JSONStringMethods
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.JSONStringMethods.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := JSONStringMethods.lexAll s | none
  let c ← JSONStringMethods.parse ts
  return JSONStringMethods.check c

theorem new_wrapper : checked r#"var convert=function(j,x){if(x==='s'){var box=new String('r');box.toString=function(){return 'ok';};box.valueOf=function(){throw new Test262Error('fallback');};return box;}return x;};assert.sameValue(JSON.stringify(['s'],convert),'["ok"]');"# = some true := by kernel_rfl
theorem different_hints : checked r#"var n=new Number(6);n.toString=function(){return 'p';};n.valueOf=function(){return 2;};assert.sameValue(JSON.stringify({p:5},[n]),'{"p":5}');assert.sameValue(JSON.stringify([1],null,n),JSON.stringify([1],null,2));"# = some true := by kernel_rfl
theorem conversion_error : checked r#"var s=new String('x');s.toString=function(){throw new Test262Error();};assert.throws(Test262Error,()=>JSON.stringify({a:1},[s]));"# = some true := by kernel_rfl
theorem getter_throws : checked r#"assert.throws(Test262Error,()=>JSON.stringify({get toJSON(){throw new Test262Error('stop');}}));"# = some true := by kernel_rfl
theorem method_return : checked r#"var list=[];list.toJSON=function(){return [{d:new Boolean(false)}];};assert.sameValue(JSON.stringify(list),'[{"d":false}]');"# = some true := by kernel_rfl
theorem conditional : checked r#"var skip=function(i,z){return z===6?undefined:z;};assert.sameValue(JSON.stringify([6,{p:6}],skip),'[null,{}]');"# = some true := by kernel_rfl
theorem bigint : checked r#"function turn(i,x){if(typeof x==='bigint')return 'B';else return x;}assert.sameValue(JSON.stringify(5n,turn),'"B"');"# = some true := by kernel_rfl

#print axioms JsProof.Test262.JSONStringMethods.Ordinary.new_wrapper
#print axioms JsProof.Test262.JSONStringMethods.Ordinary.different_hints
#print axioms JsProof.Test262.JSONStringMethods.Ordinary.conversion_error
#print axioms JsProof.Test262.JSONStringMethods.Ordinary.getter_throws
#print axioms JsProof.Test262.JSONStringMethods.Ordinary.method_return
#print axioms JsProof.Test262.JSONStringMethods.Ordinary.conditional
#print axioms JsProof.Test262.JSONStringMethods.Ordinary.bigint

end JsProof.Test262.JSONStringMethods.Ordinary
