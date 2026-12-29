import Test262JSONStringMethods
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.JSONStringMethods.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := JSONStringMethods.lexAll s | none
  let c ← JSONStringMethods.parse ts
  return JSONStringMethods.check c

theorem incorrect_hint : checked r#"var n=new Number(6);n.toString=function(){return 'p';};n.valueOf=function(){return 2;};assert.sameValue(JSON.stringify({p:false,2:true},[n]),'{"2":true}');"# = some false := by kernel_rfl
theorem wrong_error : checked r#"assert.throws(TypeError,()=>JSON.stringify([2],function(){throw new Test262Error();}));"# = some false := by kernel_rfl
theorem absent_error : checked r#"var n=new Number(6);n.toString=function(){return 'p';};n.valueOf=function(){return 2;};assert.throws(Test262Error,()=>JSON.stringify(n));"# = some false := by kernel_rfl
theorem ignored_tojson : checked r#"assert.sameValue(JSON.stringify({toJSON(){return true;}}),'{}');"# = some false := by kernel_rfl

#print axioms JsProof.Test262.JSONStringMethods.Wrong.incorrect_hint
#print axioms JsProof.Test262.JSONStringMethods.Wrong.wrong_error
#print axioms JsProof.Test262.JSONStringMethods.Wrong.absent_error
#print axioms JsProof.Test262.JSONStringMethods.Wrong.ignored_tojson

end JsProof.Test262.JSONStringMethods.Wrong
