import Test262HTMLDDAHeritage
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.HTMLDDAHeritage.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := HTMLDDAHeritage.lexAll s | none
  let c ← HTMLDDAHeritage.parse ts
  return HTMLDDAHeritage.check c

theorem skipped_readout : checked r#"var exotic=$262.IsHTMLDDA;var hits=0;Object.defineProperty(exotic,"prototype",{get:function(){hits+=1;},});assert.throws(TypeError,function(){class Sub extends exotic {}},"extends");assert.sameValue(hits,0);"# = some true := by kernel_rfl
theorem ordered : checked r#"function Parent(){}Parent.prototype=$262.IsHTMLDDA;class Sub extends Parent {}var obj=new Sub();assert(obj instanceof Sub);assert(obj instanceof Parent);"# = some true := by kernel_rfl
theorem compared : checked r#"function Parent(){}Parent.prototype=$262.IsHTMLDDA;class Sub extends Parent {}var obj=new Sub();assert(obj instanceof Sub);assert.sameValue(obj instanceof Parent,true);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.HTMLDDAHeritage.Ordinary.skipped_readout
#print axioms JsProof.Test262.HTMLDDAHeritage.Ordinary.ordered
#print axioms JsProof.Test262.HTMLDDAHeritage.Ordinary.compared

end JsProof.Test262.HTMLDDAHeritage.Ordinary
