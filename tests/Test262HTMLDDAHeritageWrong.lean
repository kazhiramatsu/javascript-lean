import Test262HTMLDDAHeritage
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.HTMLDDAHeritage.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := HTMLDDAHeritage.lexAll s | none
  let c ← HTMLDDAHeritage.parse ts
  return HTMLDDAHeritage.check c

theorem wrong_gets : checked r#"var exotic=$262.IsHTMLDDA;var hits=0;Object.defineProperty(exotic,"prototype",{get:function(){hits+=1;},});assert.throws(TypeError,function(){class Sub extends exotic {}},"extends");assert.sameValue(hits,1);"# = some false := by kernel_rfl
theorem wrong_error : checked r#"var exotic=$262.IsHTMLDDA;var hits=0;Object.defineProperty(exotic,"prototype",{get:function(){hits+=1;},});assert.throws(RangeError,function(){class Sub extends exotic {}},"extends");assert.sameValue(hits,0);"# = some false := by kernel_rfl
theorem wrong_parent : checked r#"function Parent(){}Parent.prototype=$262.IsHTMLDDA;class Sub extends Parent {}var obj=new Sub();assert(obj instanceof Sub);assert.sameValue(obj instanceof Parent,false);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.HTMLDDAHeritage.Wrong.wrong_gets
#print axioms JsProof.Test262.HTMLDDAHeritage.Wrong.wrong_error
#print axioms JsProof.Test262.HTMLDDAHeritage.Wrong.wrong_parent

end JsProof.Test262.HTMLDDAHeritage.Wrong
