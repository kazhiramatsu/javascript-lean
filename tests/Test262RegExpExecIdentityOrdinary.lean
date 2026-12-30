import Test262RegExpExecIdentity
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpExecIdentity.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpExecIdentity.lexAll s | none
  let c ← RegExpExecIdentity.parse ts
  return RegExpExecIdentity.check c

theorem object_case : checked r#"for (var result of [{}]) { assert.sameValue(RegExp.prototype[Symbol.match].call({ get global() { return false; }, exec(word) { return result; } }, 'test'), result); } for (result of [false]) { assert.throws(TypeError, () => { RegExp.prototype[Symbol.match].call({ get global() { return false; }, exec(word) { return result; } }, 'test'); }); }"# = some true := by kernel_rfl
theorem null_case : checked r#"for (var item of [null]) { assert.sameValue(RegExp.prototype[Symbol.match].call({ get global() { return false; }, exec(arg) { return item; } }, 'test'), item); } for (item of [Symbol.iterator]) { assert.throws(TypeError, () => { RegExp.prototype[Symbol.match].call({ get global() { return false; }, exec(arg) { return item; } }, 'test'); }); }"# = some true := by kernel_rfl
theorem nested : checked r#"for (var result of [[], /q/]) { assert.sameValue(RegExp.prototype[Symbol.match].call({ get global() { return false; }, exec(word) { return result; } }, 'test'), result); } for (result of ['',undefined]) { assert.throws(TypeError, () => { RegExp.prototype[Symbol.match].call({ get global() { return false; }, exec(word) { return result; } }, 'test'); }); }"# = some true := by kernel_rfl

#print axioms JsProof.Test262.RegExpExecIdentity.Ordinary.object_case
#print axioms JsProof.Test262.RegExpExecIdentity.Ordinary.null_case
#print axioms JsProof.Test262.RegExpExecIdentity.Ordinary.nested

end JsProof.Test262.RegExpExecIdentity.Ordinary
