import Test262RegExpStrictReset
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpStrictReset.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpStrictReset.lexAll s | none
  let c ← RegExpStrictReset.parse ts
  return RegExpStrictReset.check c

theorem failed_zero : checked r#"var data = 'axa'; var re = /a/g; Object.defineProperty(re, 'lastIndex', { writable: false, value: 0 }); assert.throws(TypeError, function() { data.replace(re, '!'); }); assert.sameValue(re.lastIndex, 1);"# = some false := by kernel_rfl
theorem changed : checked r#"var data = 'axa'; var re = /A/g; Object.defineProperty(re, 'lastIndex', { writable: false, value: 8 }); assert.throws(TypeError, function() { data.replace(re, ''); }); assert.sameValue(re.lastIndex, 0);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.RegExpStrictReset.Wrong.failed_zero
#print axioms JsProof.Test262.RegExpStrictReset.Wrong.changed

end JsProof.Test262.RegExpStrictReset.Wrong
