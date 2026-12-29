import Test262HTMLDDAOperators
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.HTMLDDAOperators.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := HTMLDDAOperators.lexAll s | return false
  return (HTMLDDAOperators.parse ts).isSome

theorem excluded_shadow : admitted r#"var Object=$262.IsHTMLDDA;assert(Object.is(Object,undefined));"# = false := by kernel_rfl
theorem excluded_spaced : admitted r#"var x=$262.IsHTMLDDA;assert.sameValue(x?? =2,2);"# = false := by kernel_rfl
theorem excluded_separated : admitted r#"assert($262.IsHTMLDDA ! == null);"# = false := by kernel_rfl
theorem excluded_bad_lhs : admitted r#"assert.sameValue(!$262.IsHTMLDDA&&=true,true);"# = false := by kernel_rfl
theorem excluded_poisoned_getter : admitted r#"assert($262['IsHTMLDDA']==null);"# = false := by kernel_rfl
theorem excluded_doubled : admitted r#"var a=$262.IsHTMLDDA;var a=1;assert(a===1);"# = false := by kernel_rfl
theorem excluded_return_asi : admitted r#"assert.sameValue((function(){switch(1){case 1:return/*
*/5;}})(),5);"# = false := by kernel_rfl
theorem excluded_throw_asi : admitted r#"if(false){throw
new Test262Error('a');}else{x=0;}"# = false := by kernel_rfl
theorem excluded_partial : admitted r#"var x=1;assert(x===1);x=2;"# = false := by kernel_rfl
theorem excluded_names : admitted r#"var arguments=1;assert(arguments===1);"# = false := by kernel_rfl

#print axioms JsProof.Test262.HTMLDDAOperators.Boundary.excluded_shadow
#print axioms JsProof.Test262.HTMLDDAOperators.Boundary.excluded_spaced
#print axioms JsProof.Test262.HTMLDDAOperators.Boundary.excluded_separated
#print axioms JsProof.Test262.HTMLDDAOperators.Boundary.excluded_bad_lhs
#print axioms JsProof.Test262.HTMLDDAOperators.Boundary.excluded_poisoned_getter
#print axioms JsProof.Test262.HTMLDDAOperators.Boundary.excluded_doubled
#print axioms JsProof.Test262.HTMLDDAOperators.Boundary.excluded_return_asi
#print axioms JsProof.Test262.HTMLDDAOperators.Boundary.excluded_throw_asi
#print axioms JsProof.Test262.HTMLDDAOperators.Boundary.excluded_partial
#print axioms JsProof.Test262.HTMLDDAOperators.Boundary.excluded_names

end JsProof.Test262.HTMLDDAOperators.Boundary
