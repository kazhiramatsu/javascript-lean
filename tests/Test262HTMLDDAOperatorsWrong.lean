import Test262HTMLDDAOperators
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.HTMLDDAOperators.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := HTMLDDAOperators.lexAll s | none
  let c ← HTMLDDAOperators.parse ts
  return HTMLDDAOperators.check c

theorem wrong_type : checked r#"assert.sameValue(typeof $262.IsHTMLDDA,"function");"# = some false := by kernel_rfl
theorem wrong_null : checked r#"assert($262.IsHTMLDDA===null);"# = some false := by kernel_rfl
theorem wrong_reverse : checked r#"assert(undefined!=$262.IsHTMLDDA);"# = some false := by kernel_rfl
theorem wrong_negation : checked r#"assert(!!$262.IsHTMLDDA);"# = some false := by kernel_rfl
theorem wrong_label : checked r#"var v=$262.IsHTMLDDA;assert.sameValue((function(){switch(v){case null:return 8;case v:return 7;}})(),8);"# = some false := by kernel_rfl
theorem wrong_branch : checked r#"var h=$262.IsHTMLDDA;assert.sameValue(h??4,4);"# = some false := by kernel_rfl
theorem wrong_write : checked r#"var x=$262.IsHTMLDDA;assert.sameValue(x||=1,1);assert.sameValue(x,$262.IsHTMLDDA);"# = some false := by kernel_rfl
theorem wrong_coercion : checked r#"assert.sameValue($262.IsHTMLDDA&&0,false);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.HTMLDDAOperators.Wrong.wrong_type
#print axioms JsProof.Test262.HTMLDDAOperators.Wrong.wrong_null
#print axioms JsProof.Test262.HTMLDDAOperators.Wrong.wrong_reverse
#print axioms JsProof.Test262.HTMLDDAOperators.Wrong.wrong_negation
#print axioms JsProof.Test262.HTMLDDAOperators.Wrong.wrong_label
#print axioms JsProof.Test262.HTMLDDAOperators.Wrong.wrong_branch
#print axioms JsProof.Test262.HTMLDDAOperators.Wrong.wrong_write
#print axioms JsProof.Test262.HTMLDDAOperators.Wrong.wrong_coercion

end JsProof.Test262.HTMLDDAOperators.Wrong
