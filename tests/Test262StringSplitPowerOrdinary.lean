import Test262StringSplitPower
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringSplitPower.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := StringSplitPower.lexAll s | none
  let c ← StringSplitPower.parse ts
  return StringSplitPower.check c

theorem zero_power : checked r#"var txt='A'; var v=txt.split(undefined,2 ** 32); assert.sameValue(Array.isArray(v),true); assert.sameValue(v.length,0);"# = some true := by kernel_rfl
theorem reassigned : checked r#"var txt='A'; var v=txt.split(undefined,false); assert.sameValue(Array.isArray(v),true); assert.sameValue(v.length,0); v=txt.split(undefined,2**16); assert.sameValue(Array.isArray(v),true); assert.sameValue(v.length,1); assert.sameValue(v[0],txt);"# = some true := by kernel_rfl
theorem value_method : checked r#"var txt='A'; var v=txt.split(undefined,{valueOf(){return undefined;}}); assert.sameValue(Array.isArray(v),true); assert.sameValue(v.length,0);"# = some true := by kernel_rfl
theorem after_plus : checked r#"var txt='A'; var v=txt.split(undefined,2 ** 32 + 1); assert.sameValue(Array.isArray(v),true); assert.sameValue(v.length,1); assert.sameValue(v[0],txt);"# = some true := by kernel_rfl
theorem default_limit : checked r#"var txt='A'; var v=txt.split(undefined,undefined); assert.sameValue(Array.isArray(v),true); assert.sameValue(v.length,1); assert.sameValue(v[0],txt);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.StringSplitPower.Ordinary.zero_power
#print axioms JsProof.Test262.StringSplitPower.Ordinary.reassigned
#print axioms JsProof.Test262.StringSplitPower.Ordinary.value_method
#print axioms JsProof.Test262.StringSplitPower.Ordinary.after_plus
#print axioms JsProof.Test262.StringSplitPower.Ordinary.default_limit

end JsProof.Test262.StringSplitPower.Ordinary
