import Test262HTMLDDAOperators
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.HTMLDDAOperators.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := HTMLDDAOperators.lexAll s | none
  let c ← HTMLDDAOperators.parse ts
  return HTMLDDAOperators.check c

theorem two_aliases : checked r#"var tag=$262.IsHTMLDDA;var copy=tag;assert(copy==null);assert(tag!==null);assert.sameValue(Object.is(copy,tag),true);"# = some true := by kernel_rfl
theorem same_after_skip : checked r#"var value=$262.IsHTMLDDA;assert.sameValue(value??=unknown,value);assert.sameValue(value&&=unknown,value);assert.sameValue(value||=7,7);assert.sameValue(value,7);"# = some true := by kernel_rfl
theorem labels : checked r#"var d=$262.IsHTMLDDA;assert.sameValue((function(){switch(d){case null:return 9;case d:return 4;case never:return 1;}})(),4);"# = some true := by kernel_rfl
theorem bound_type : checked r#"var IsHTMLDDA=$262.IsHTMLDDA;assert(typeof IsHTMLDDA==="undefined");assert(typeof IsHTMLDDA!=="function");assert(!IsHTMLDDA);"# = some true := by kernel_rfl
theorem guards : checked r#"var flag=0;if($262.IsHTMLDDA){throw new Test262Error('bad');}else{flag=9;}assert.sameValue(flag,9);"# = some true := by kernel_rfl
theorem ordered : checked r#"var x=y;var y=$262.IsHTMLDDA;assert.sameValue(x,undefined);assert.sameValue(y?unresolved:x,undefined);"# = some true := by kernel_rfl
theorem identity_numbers : checked r#"assert.sameValue(Object.is(-0,0),false);assert(-0===0);assert.sameValue(Object.is(NaN,NaN),true);assert(NaN!==NaN);"# = some true := by kernel_rfl
theorem changed_right : checked r#"var d=$262.IsHTMLDDA;assert.sameValue(d||=1,d);assert.sameValue(d,1);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.HTMLDDAOperators.Ordinary.two_aliases
#print axioms JsProof.Test262.HTMLDDAOperators.Ordinary.same_after_skip
#print axioms JsProof.Test262.HTMLDDAOperators.Ordinary.labels
#print axioms JsProof.Test262.HTMLDDAOperators.Ordinary.bound_type
#print axioms JsProof.Test262.HTMLDDAOperators.Ordinary.guards
#print axioms JsProof.Test262.HTMLDDAOperators.Ordinary.ordered
#print axioms JsProof.Test262.HTMLDDAOperators.Ordinary.identity_numbers
#print axioms JsProof.Test262.HTMLDDAOperators.Ordinary.changed_right

end JsProof.Test262.HTMLDDAOperators.Ordinary
