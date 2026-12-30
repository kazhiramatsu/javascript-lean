import Test262RegExpExecIdentity
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpExecIdentity.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := RegExpExecIdentity.lexAll s | return false
  return (RegExpExecIdentity.parse ts).isSome

theorem excluded_formal : admitted r#"for (var result of [null]) { assert.sameValue(RegExp.prototype[Symbol.match].call({ get global() { return false; }, exec(result) { return result; } }, 'test'), result); } for (result of [1]) { assert.throws(TypeError, () => { RegExp.prototype[Symbol.match].call({ get global() { return false; }, exec(result) { return result; } }, 'test'); }); }"# = false := by kernel_rfl
theorem excluded_wrong_capture : admitted r#"for (var result of [{}]) { assert.sameValue(RegExp.prototype[Symbol.match].call({ get global() { return false; }, exec(word) { return other; } }, 'test'), result); } for (result of [false]) { assert.throws(TypeError, () => { RegExp.prototype[Symbol.match].call({ get global() { return false; }, exec(word) { return result; } }, 'test'); }); }"# = false := by kernel_rfl
theorem excluded_accessor : admitted r#"for (var result of [{}]) { assert.sameValue(RegExp.prototype[Symbol.match].call({ get flags() { return false; }, exec(word) { return result; } }, 'test'), result); } for (result of [false]) { assert.throws(TypeError, () => { RegExp.prototype[Symbol.match].call({ get global() { return false; }, exec(word) { return result; } }, 'test'); }); }"# = false := by kernel_rfl
theorem excluded_mutate : admitted r#"for (var result of [{}]) { assert.sameValue(RegExp.prototype[Symbol.match].call({ get global() { result = {}; return false; }, exec(word) { return result; } }, 'test'), result); } for (result of [false]) { assert.throws(TypeError, () => { RegExp.prototype[Symbol.match].call({ get global() { return false; }, exec(word) { return result; } }, 'test'); }); }"# = false := by kernel_rfl
theorem excluded_different : admitted r#"for (var result of [{}]) { assert.sameValue(RegExp.prototype[Symbol.match].call({ get global() { return false; }, exec(word) { return result; } }, 'test'), result); } for (other of [false]) { assert.throws(TypeError, () => { RegExp.prototype[Symbol.match].call({ get global() { return false; }, exec(word) { return result; } }, 'test'); }); }"# = false := by kernel_rfl
theorem excluded_line : admitted r#"for (var result of [{}]) { assert.sameValue(RegExp.prototype[Symbol.match].call({ get global() { return false; }, exec(word) { return
result; } }, 'test'), result); } for (result of [false]) { assert.throws(TypeError, () => { RegExp.prototype[Symbol.match].call({ get global() { return false; }, exec(word) { return result; } }, 'test'); }); }"# = false := by kernel_rfl
theorem excluded_reserved : admitted r#"for (var assert of [null]) { assert.sameValue(RegExp.prototype[Symbol.match].call({ get global() { return false; }, exec(word) { return assert; } }, 'test'), assert); } for (assert of [true]) { assert.throws(TypeError, () => { RegExp.prototype[Symbol.match].call({ get global() { return false; }, exec(word) { return assert; } }, 'test'); }); }"# = false := by kernel_rfl

#print axioms JsProof.Test262.RegExpExecIdentity.Boundary.excluded_formal
#print axioms JsProof.Test262.RegExpExecIdentity.Boundary.excluded_wrong_capture
#print axioms JsProof.Test262.RegExpExecIdentity.Boundary.excluded_accessor
#print axioms JsProof.Test262.RegExpExecIdentity.Boundary.excluded_mutate
#print axioms JsProof.Test262.RegExpExecIdentity.Boundary.excluded_different
#print axioms JsProof.Test262.RegExpExecIdentity.Boundary.excluded_line
#print axioms JsProof.Test262.RegExpExecIdentity.Boundary.excluded_reserved

end JsProof.Test262.RegExpExecIdentity.Boundary
