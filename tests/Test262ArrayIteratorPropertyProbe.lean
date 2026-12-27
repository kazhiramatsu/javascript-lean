import Test262ArrayIteratorProperty
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ArrayIteratorProperty.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem probe_direct : checked r#"var proto=Object.getPrototypeOf([][Symbol.iterator]());assert.sameValue('Array Iterator',proto[Symbol.toStringTag],'own');verifyProperty(proto,Symbol.toStringTag,{configurable:true,enumerable:false,writable:false});"# = some true := by kernel_rfl

theorem probe_value : checked r#"var proto=Object.getPrototypeOf([][Symbol.iterator]());assert.sameValue('Array Iterator',proto[Symbol.toStringTag],'own');verifyProperty(proto,Symbol.toStringTag,{value:'Array Iterator',configurable:true,enumerable:false,writable:false});"# = some true := by kernel_rfl

end JsProof.Test262.ArrayIteratorProperty.Controls

#print axioms JsProof.Test262.ArrayIteratorProperty.Controls.probe_direct
#print axioms JsProof.Test262.ArrayIteratorProperty.Controls.probe_value
