import Test262StringArrayIndex
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringArrayIndex.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := StringArrayIndex.lexAll s | none
  let c ← StringArrayIndex.parse ts
  return StringArrayIndex.check c

theorem both_directions : checked r#"var arr=new Array('x','xx','x');if(arr.indexOf('x')!==0){throw new Test262Error('index'+arr.indexOf('x'));}if(arr.lastIndexOf('x')!==2){throw new Test262Error('index'+arr.lastIndexOf('x'));}"# = some true := by kernel_rfl
theorem single_string : checked r#"var arr=new Array('3');if(arr.indexOf('3')!==0){throw new Test262Error('index'+arr.indexOf('3'));}"# = some true := by kernel_rfl
theorem not_substring : checked r#"var arr=new Array('a','bc');if(arr.lastIndexOf('b')!==-1){throw new Test262Error('index'+arr.lastIndexOf('b'));}"# = some true := by kernel_rfl

#print axioms JsProof.Test262.StringArrayIndex.Ordinary.both_directions
#print axioms JsProof.Test262.StringArrayIndex.Ordinary.single_string
#print axioms JsProof.Test262.StringArrayIndex.Ordinary.not_substring

end JsProof.Test262.StringArrayIndex.Ordinary
