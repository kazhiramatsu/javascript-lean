import Test262StringSplitPower
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringSplitPower.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := StringSplitPower.lexAll s | none
  let c ← StringSplitPower.parse ts
  return StringSplitPower.check c

theorem zero_ignored : checked r#"var txt='A'; var v=txt.split(undefined,2 ** 33); assert.sameValue(Array.isArray(v),true); assert.sameValue(v.length,1); assert.sameValue(v[0],txt);"# = some false := by kernel_rfl
theorem index_missing : checked r#"var txt='A'; var v=txt.split(undefined,NaN); assert.sameValue(Array.isArray(v),true); assert.sameValue(v.length,0); assert.sameValue(v[0],txt);"# = some false := by kernel_rfl
theorem object_ignored : checked r#"var txt='A'; var v=txt.split(undefined,{valueOf(){return 2;}}); assert.sameValue(Array.isArray(v),true); assert.sameValue(v.length,0);"# = some false := by kernel_rfl
theorem no_array : checked r#"var txt='A'; var v=txt.split(undefined,null); assert.sameValue(Array.isArray(v),false); assert.sameValue(v.length,0);"# = some false := by kernel_rfl
theorem forgot_plus : checked r#"var txt='A'; var v=txt.split(undefined,2 ** 32 + 1); assert.sameValue(Array.isArray(v),true); assert.sameValue(v.length,0);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.StringSplitPower.Wrong.zero_ignored
#print axioms JsProof.Test262.StringSplitPower.Wrong.index_missing
#print axioms JsProof.Test262.StringSplitPower.Wrong.object_ignored
#print axioms JsProof.Test262.StringSplitPower.Wrong.no_array
#print axioms JsProof.Test262.StringSplitPower.Wrong.forgot_plus

end JsProof.Test262.StringSplitPower.Wrong
