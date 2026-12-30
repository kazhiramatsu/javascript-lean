import Test262StringArrayIndex
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringArrayIndex.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := StringArrayIndex.lexAll s | return false
  return (StringArrayIndex.parse ts).isSome

theorem excluded_mutated : admitted r#"var arr=new Array('3');arr[0]='';if(arr.indexOf('3')!==0){throw new Test262Error('index'+arr.indexOf('3'));}"# = false := by kernel_rfl
theorem excluded_number : admitted r#"var arr=new Array(3);if(arr.indexOf('3')!==0){throw new Test262Error('index'+arr.indexOf('3'));}"# = false := by kernel_rfl
theorem excluded_wrong_shadow : admitted r#"var Array=new Array('3');if(Array.indexOf('3')!==0){throw new Test262Error('index'+Array.indexOf('3'));}"# = false := by kernel_rfl
theorem excluded_wrong_call : admitted r#"var arr=new Array('a','bc');if(arr.indexOf('b')!==-1){throw new Test262Error('index'+arr.lastIndexOf('b'));}"# = false := by kernel_rfl
theorem excluded_restricted : admitted r#"var arr=new Array('a','bc');if(arr.lastIndexOf('b')!==-1){throw
new Test262Error('index'+arr.lastIndexOf('b'));}"# = false := by kernel_rfl
theorem excluded_from_index : admitted r#"var arr=new Array('3');if(arr.indexOf('3',0)!==0){throw new Test262Error('index'+arr.indexOf('3'));}"# = false := by kernel_rfl

#print axioms JsProof.Test262.StringArrayIndex.Boundary.excluded_mutated
#print axioms JsProof.Test262.StringArrayIndex.Boundary.excluded_number
#print axioms JsProof.Test262.StringArrayIndex.Boundary.excluded_wrong_shadow
#print axioms JsProof.Test262.StringArrayIndex.Boundary.excluded_wrong_call
#print axioms JsProof.Test262.StringArrayIndex.Boundary.excluded_restricted
#print axioms JsProof.Test262.StringArrayIndex.Boundary.excluded_from_index

end JsProof.Test262.StringArrayIndex.Boundary
