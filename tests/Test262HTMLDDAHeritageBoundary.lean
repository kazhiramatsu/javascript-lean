import Test262HTMLDDAHeritage
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.HTMLDDAHeritage.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := HTMLDDAHeritage.lexAll s | return false
  return (HTMLDDAHeritage.parse ts).isSome

theorem excluded_self : admitted r#"var exotic=$262.IsHTMLDDA;var hits=0;Object.defineProperty(exotic,"prototype",{get:function(){hits+=1;},});assert.throws(TypeError,function(){class exotic extends exotic {}},"extends");assert.sameValue(hits,0);"# = false := by kernel_rfl
theorem excluded_computed : admitted r#"var exotic=$262.IsHTMLDDA;var hits=0;Object.defineProperty(exotic,exotic.prototype,{get:function(){hits+=1;},});assert.throws(TypeError,function(){class Sub extends exotic {}},"extends");assert.sameValue(hits,0);"# = false := by kernel_rfl
theorem excluded_assignment : admitted r#"var exotic=$262.IsHTMLDDA;var hits=0;Object.defineProperty(exotic,"prototype",{get:function(){total+=1;},});assert.throws(TypeError,function(){class Sub extends exotic {}},"extends");assert.sameValue(hits,0);"# = false := by kernel_rfl
theorem excluded_helper : admitted r#"var Object=$262.IsHTMLDDA;var hits=0;Object.defineProperty(Object,"prototype",{get:function(){hits+=1;},});assert.throws(TypeError,function(){class Sub extends Object {}},"extends");assert.sameValue(hits,0);"# = false := by kernel_rfl
theorem excluded_foreign : admitted r#"function Parent(){}Parent.prototype=$262.IsHTMLDDA;class Sub extends Parent {}var obj=new Parent();assert(obj instanceof Sub);assert(obj instanceof Parent);"# = false := by kernel_rfl
theorem excluded_wrong_ctor : admitted r#"function Parent(){}Parent.prototype=$262.IsHTMLDDA;class Sub extends Parent {}var obj=new Sub();assert(obj instanceof Sub);assert(obj instanceof Sub);"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"function Parent(){}Parent.prototype=$262.IsHTMLDDA;class Sub extends Parent {}var Sub=new Sub();assert(Sub instanceof Sub);assert(Sub instanceof Parent);"# = false := by kernel_rfl
theorem excluded_custom : admitted r#"function Parent(){}Parent.prototype=$262.IsHTMLDDA;class Sub extends Parent {constructor(){super();}}var obj=new Sub();assert(obj instanceof Sub);assert(obj instanceof Parent);"# = false := by kernel_rfl

#print axioms JsProof.Test262.HTMLDDAHeritage.Boundary.excluded_self
#print axioms JsProof.Test262.HTMLDDAHeritage.Boundary.excluded_computed
#print axioms JsProof.Test262.HTMLDDAHeritage.Boundary.excluded_assignment
#print axioms JsProof.Test262.HTMLDDAHeritage.Boundary.excluded_helper
#print axioms JsProof.Test262.HTMLDDAHeritage.Boundary.excluded_foreign
#print axioms JsProof.Test262.HTMLDDAHeritage.Boundary.excluded_wrong_ctor
#print axioms JsProof.Test262.HTMLDDAHeritage.Boundary.excluded_shadow
#print axioms JsProof.Test262.HTMLDDAHeritage.Boundary.excluded_custom

end JsProof.Test262.HTMLDDAHeritage.Boundary
