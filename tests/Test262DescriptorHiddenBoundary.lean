import Test262DescriptorHidden
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DescriptorHidden.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := SearchScripts.lexAll s | return false
  return (DescriptorHidden.parse ts).isSome

theorem excluded_wrong_var : admitted r#"var t={}; Object.defineProperty(t,'x',{value:1}); for(var p in t){assert.notSameValue(other,'x');}"# = false := by kernel_rfl
theorem excluded_equality : admitted r#"var t={}; Object.defineProperty(t,'x',{value:1}); for(var p in t){assert.sameValue(p,'x');}"# = false := by kernel_rfl
theorem excluded_mutation : admitted r#"var t={}; Object.defineProperty(t,'x',{value:1}); for(var p in t){assert.notSameValue(p,'x'); t.y=1;}"# = false := by kernel_rfl
theorem excluded_alias : admitted r#"var t={}; Object.defineProperty(t,'x',{value:1}); for(var t in t){assert.notSameValue(t,'x');}"# = false := by kernel_rfl
theorem excluded_no_definition : admitted r#"var t={}; for(var p in t){assert.notSameValue(p,'x');}"# = false := by kernel_rfl
theorem excluded_prototype : admitted r#"var t={}; Object.defineProperty(t,'__proto__',{value:1}); for(var p in t){assert.notSameValue(p,'x');}"# = false := by kernel_rfl
theorem excluded_iterable : admitted r#"var t={}; Object.defineProperty(t,'x',{value:1}); for(var p of t){assert.notSameValue(p,'x');}"# = false := by kernel_rfl

#print axioms JsProof.Test262.DescriptorHidden.Boundary.excluded_wrong_var
#print axioms JsProof.Test262.DescriptorHidden.Boundary.excluded_equality
#print axioms JsProof.Test262.DescriptorHidden.Boundary.excluded_mutation
#print axioms JsProof.Test262.DescriptorHidden.Boundary.excluded_alias
#print axioms JsProof.Test262.DescriptorHidden.Boundary.excluded_no_definition
#print axioms JsProof.Test262.DescriptorHidden.Boundary.excluded_prototype
#print axioms JsProof.Test262.DescriptorHidden.Boundary.excluded_iterable
end JsProof.Test262.DescriptorHidden.Boundary
