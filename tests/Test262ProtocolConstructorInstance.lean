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

theorem instance_search : checked r#"assert.sameValue(isConstructor(RegExp.prototype[Symbol.search]),false, 'helper');assert.throws(TypeError,()=>{let rx = new RegExp(''); new rx[Symbol.search]();});"# = some true := by kernel_rfl

theorem instance_replace : checked r#"assert.sameValue(isConstructor(RegExp.prototype[Symbol.replace]),false, 'helper');assert.throws(TypeError,()=>{let rx = new RegExp(''); new rx[Symbol.replace]();});"# = some true := by kernel_rfl

theorem instance_all : checked r#"assert.sameValue(isConstructor(RegExp.prototype[Symbol.matchAll]),false, 'helper');assert.throws(TypeError,()=>{let rx = new RegExp(''); new rx[Symbol.matchAll]();});"# = some true := by kernel_rfl

end JsProof.Test262.ProtocolConstructor.Controls

#print axioms JsProof.Test262.ProtocolConstructor.Controls.instance_search
#print axioms JsProof.Test262.ProtocolConstructor.Controls.instance_replace
#print axioms JsProof.Test262.ProtocolConstructor.Controls.instance_all
