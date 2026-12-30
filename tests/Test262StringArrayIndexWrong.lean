import Test262StringArrayIndex
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringArrayIndex.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := StringArrayIndex.lexAll s | none
  let c ← StringArrayIndex.parse ts
  return StringArrayIndex.check c

theorem starts_at_zero : checked r#"var arr=new Array('x','xx','x');if(arr.lastIndexOf('x')!==0){throw new Test262Error('index'+arr.lastIndexOf('x'));}"# = some false := by kernel_rfl
theorem as_length : checked r#"var arr=new Array('3');if(arr.indexOf('3')!==-1){throw new Test262Error('index'+arr.indexOf('3'));}"# = some false := by kernel_rfl
theorem partial_match : checked r#"var arr=new Array('a','bc');if(arr.lastIndexOf('b')!==1){throw new Test262Error('index'+arr.lastIndexOf('b'));}"# = some false := by kernel_rfl

#print axioms JsProof.Test262.StringArrayIndex.Wrong.starts_at_zero
#print axioms JsProof.Test262.StringArrayIndex.Wrong.as_length
#print axioms JsProof.Test262.StringArrayIndex.Wrong.partial_match

end JsProof.Test262.StringArrayIndex.Wrong
