import Test262RegExpNegativeIndex
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpNegativeIndex.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := RegExpNegativeIndex.lexAll s | return false
  return (RegExpNegativeIndex.parse ts).isSome

theorem excluded_unprobed_power : admitted r#"var pattern=/mn/gi; var string='0MNz'; var indices=[-Math.pow(2,31),]; for(var index of indices){ pattern.lastIndex=index;var result=pattern.exec(string); assert.sameValue(result.index,1);assert.sameValue(result.length,1); assert.sameValue(result[0],'MN');assert.sameValue(pattern.lastIndex,3); }"# = false := by kernel_rfl
theorem excluded_altered_base : admitted r#"var pattern=/mn/gi; var string='0MNz'; var indices=[-Math.pow(3,32),]; for(var index of indices){ pattern.lastIndex=index;var result=pattern.exec(string); assert.sameValue(result.index,1);assert.sameValue(result.length,1); assert.sameValue(result[0],'MN');assert.sameValue(pattern.lastIndex,3); }"# = false := by kernel_rfl
theorem excluded_hole : admitted r#"var pattern=/mn/gi; var string='0MNz'; var indices=[-1,,-4,]; for(var index of indices){ pattern.lastIndex=index;var result=pattern.exec(string); assert.sameValue(result.index,1);assert.sameValue(result.length,1); assert.sameValue(result[0],'MN');assert.sameValue(pattern.lastIndex,3); }"# = false := by kernel_rfl
theorem excluded_another_call : admitted r#"var pattern=/mn/gi; var string='0MNz'; var indices=[-extra(),]; for(var index of indices){ pattern.lastIndex=index;var result=pattern.exec(string); assert.sameValue(result.index,1);assert.sameValue(result.length,1); assert.sameValue(result[0],'MN');assert.sameValue(pattern.lastIndex,3); }"# = false := by kernel_rfl
theorem excluded_wrong_operator : admitted r#"var pattern=/mn/gi; var string='0MNz'; var indices=[-Math.pow(2,32)**2,]; for(var index of indices){ pattern.lastIndex=index;var result=pattern.exec(string); assert.sameValue(result.index,1);assert.sameValue(result.length,1); assert.sameValue(result[0],'MN');assert.sameValue(pattern.lastIndex,3); }"# = false := by kernel_rfl
theorem excluded_subject : admitted r#"var pattern=/mn/gi; var string='0MNz'; var indices=[ -Math.pow(2,32)*2,-Math.pow(2,32),-(Math.pow(2,32)+1),-Math.pow(2,40),]; for(var index of indices){ pattern.lastIndex=index;var result=pattern.exec(index); assert.sameValue(result.index,1);assert.sameValue(result.length,1); assert.sameValue(result[0],'MN');assert.sameValue(pattern.lastIndex,3); }"# = false := by kernel_rfl
theorem excluded_wrong_comparison : admitted r#"var pattern=/mn/gi; var string='0MNz'; var indices=[ -Math.pow(2,32)*2,-Math.pow(2,32),-(Math.pow(2,32)+1),-Math.pow(2,40),]; for(var index of indices){ pattern.lastIndex=index;var result=pattern.exec(string); assert.sameValue(result.input,1);assert.sameValue(result.length,1); assert.sameValue(result[0],'MN');assert.sameValue(pattern.lastIndex,3); }"# = false := by kernel_rfl
theorem excluded_alias : admitted r#"var pattern=/mn/gi; var string='0MNz'; var indices=[ -Math.pow(2,32)*2,-Math.pow(2,32),-(Math.pow(2,32)+1),-Math.pow(2,40),]; for(var index of other){ pattern.lastIndex=index;var result=pattern.exec(string); assert.sameValue(result.index,1);assert.sameValue(result.length,1); assert.sameValue(result[0],'MN');assert.sameValue(pattern.lastIndex,3); }"# = false := by kernel_rfl
theorem excluded_quoted : admitted r#"var pattern='/mn/g'; var string='0MNz'; var indices=[ -Math.pow(2,32)*2,-Math.pow(2,32),-(Math.pow(2,32)+1),-Math.pow(2,40),]; for(var index of indices){ pattern.lastIndex=index;var result=pattern.exec(string); assert.sameValue(result.index,1);assert.sameValue(result.length,1); assert.sameValue(result[0],'MN');assert.sameValue(pattern.lastIndex,3); }"# = false := by kernel_rfl
theorem excluded_unsupported : admitted r#"var pattern=/mn/gi; var string='0MNz'; var indices=[ -Math.pow(2,32)*2,-Math.pow(2,32),-(Math.pow(2,32)+1),-Math.pow(2,40),]; for(var index of indices){ pattern.lastIndex=index;var result=pattern.exec(string); assert.sameValue(result.index,1);assert.sameValue(result.length,1); assert.sameValue(result[0],'MN');assert.sameValue(pattern.lastIndex,3); }other();"# = false := by kernel_rfl

#print axioms JsProof.Test262.RegExpNegativeIndex.Boundary.excluded_unprobed_power
#print axioms JsProof.Test262.RegExpNegativeIndex.Boundary.excluded_altered_base
#print axioms JsProof.Test262.RegExpNegativeIndex.Boundary.excluded_hole
#print axioms JsProof.Test262.RegExpNegativeIndex.Boundary.excluded_another_call
#print axioms JsProof.Test262.RegExpNegativeIndex.Boundary.excluded_wrong_operator
#print axioms JsProof.Test262.RegExpNegativeIndex.Boundary.excluded_subject
#print axioms JsProof.Test262.RegExpNegativeIndex.Boundary.excluded_wrong_comparison
#print axioms JsProof.Test262.RegExpNegativeIndex.Boundary.excluded_alias
#print axioms JsProof.Test262.RegExpNegativeIndex.Boundary.excluded_quoted
#print axioms JsProof.Test262.RegExpNegativeIndex.Boundary.excluded_unsupported

end JsProof.Test262.RegExpNegativeIndex.Boundary
