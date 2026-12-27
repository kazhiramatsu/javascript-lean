import Test262ProtocolConstructor
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ProtocolConstructor.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem own_iterator : checked r#"assert.sameValue(isConstructor(String.prototype[Symbol.iterator]),false, 'helper');assert.throws(TypeError,()=>{new String.prototype[Symbol.iterator]();});"# = some true := by kernel_rfl

theorem own_match : checked r#"assert.sameValue(isConstructor(RegExp.prototype[Symbol.match]),false, 'helper');assert.throws(TypeError,()=>{new RegExp.prototype[Symbol.match]();});"# = some true := by kernel_rfl

end JsProof.Test262.ProtocolConstructor.Controls

#print axioms JsProof.Test262.ProtocolConstructor.Controls.own_iterator
#print axioms JsProof.Test262.ProtocolConstructor.Controls.own_match
