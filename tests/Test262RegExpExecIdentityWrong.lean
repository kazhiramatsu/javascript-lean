import Test262RegExpExecIdentity
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpExecIdentity.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpExecIdentity.lexAll s | none
  let c ← RegExpExecIdentity.parse ts
  return RegExpExecIdentity.check c

theorem wrong_class : checked r#"for (var result of [{}]) { assert.sameValue(RegExp.prototype[Symbol.match].call({ get global() { return false; }, exec(word) { return result; } }, 'test'), result); } for (result of [true]) { assert.throws(RangeError, () => { RegExp.prototype[Symbol.match].call({ get global() { return false; }, exec(word) { return result; } }, 'test'); }); }"# = some false := by kernel_rfl
theorem valid_return : checked r#"for (var result of [null]) { assert.sameValue(RegExp.prototype[Symbol.match].call({ get global() { return false; }, exec(word) { return result; } }, 'test'), result); } for (result of [{}]) { assert.throws(TypeError, () => { RegExp.prototype[Symbol.match].call({ get global() { return false; }, exec(word) { return result; } }, 'test'); }); }"# = some false := by kernel_rfl

#print axioms JsProof.Test262.RegExpExecIdentity.Wrong.wrong_class
#print axioms JsProof.Test262.RegExpExecIdentity.Wrong.valid_return

end JsProof.Test262.RegExpExecIdentity.Wrong
