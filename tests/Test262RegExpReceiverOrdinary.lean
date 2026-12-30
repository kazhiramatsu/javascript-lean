import Test262RegExpReceiver
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpReceiver.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpReceiver.lexAll s | none
  let c ← RegExpReceiver.parse ts
  return RegExpReceiver.check c

theorem match_only : checked r#"for (var it of [null,Symbol.split]) {assert.throws(TypeError,()=>RegExp.prototype[Symbol.match].call(it));}"# = some true := by kernel_rfl
theorem search_only : checked r#"for (var it of [true,undefined,-0,5n]) {assert.throws(TypeError,()=>RegExp.prototype[Symbol.search].call(it));}"# = some true := by kernel_rfl
theorem substitution : checked r#"for (var it of ["sample",Symbol.species]) {assert.throws(TypeError,()=>RegExp.prototype[Symbol.replace].call(it));}"# = some true := by kernel_rfl
theorem separator : checked r#"for (var it of [false,30]) {assert.throws(TypeError,()=>RegExp.prototype[Symbol.split].call(it));}"# = some true := by kernel_rfl

#print axioms JsProof.Test262.RegExpReceiver.Ordinary.match_only
#print axioms JsProof.Test262.RegExpReceiver.Ordinary.search_only
#print axioms JsProof.Test262.RegExpReceiver.Ordinary.substitution
#print axioms JsProof.Test262.RegExpReceiver.Ordinary.separator

end JsProof.Test262.RegExpReceiver.Ordinary
