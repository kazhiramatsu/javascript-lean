import Test262EnumerationIntrinsic
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EnumerationIntrinsic.Helper

private def checked (m : DescriptorScripts.Modes) (helper : Bool) (s : String) : Option Bool := do
  let .ok ts := EnumerationIntrinsic.lexAll s | none
  let p ← EnumerationIntrinsic.parse ts
  return EnumerationIntrinsic.check m helper p

theorem indirect : checked .both true r#"function trap(){throw new Test262Error("unused");}trap.values=Object.values;var global=Function("return this;")();global.Object=trap;assert.sameValue(Object,trap);assert.sameValue(Object.values("xy").length,2);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.EnumerationIntrinsic.Helper.indirect
end JsProof.Test262.EnumerationIntrinsic.Helper
