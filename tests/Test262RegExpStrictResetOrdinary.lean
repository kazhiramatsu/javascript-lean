import Test262RegExpStrictReset
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpStrictReset.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpStrictReset.lexAll s | none
  let c ← RegExpStrictReset.parse ts
  return RegExpStrictReset.check c

theorem same_zero : checked r#"var data = 'axa'; var re = /a/g; Object.defineProperty(re, 'lastIndex', { writable: false }); assert.throws(TypeError, function() { data.match(re); });"# = some true := by kernel_rfl
theorem nonzero_miss : checked r#"var data = 'axa'; var re = /Q/g; Object.defineProperty(re, 'lastIndex', { writable: false, value: 2 }); assert.throws(TypeError, function() { data.match(re); });"# = some true := by kernel_rfl
theorem replacement : checked r#"var data = 'axa'; var re = /a/g; Object.defineProperty(re, 'lastIndex', { writable: false, value: 4 }); assert.throws(TypeError, function() { data.replace(re, '$$'); }); assert.sameValue(re.lastIndex, 4);"# = some true := by kernel_rfl
theorem reuse : checked r#"var data = 'axa'; var q = /z/g; Object.defineProperty(q, 'lastIndex', { writable: false }); assert.throws(TypeError, function() { data.replace(q, ''); }); assert.sameValue(q.lastIndex, 0);
var re = /x/g; Object.defineProperty(re, 'lastIndex', { writable: false, value: 3 }); assert.throws(TypeError, function() { data.replace(re, '_'); }); assert.sameValue(re.lastIndex, 3);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.RegExpStrictReset.Ordinary.same_zero
#print axioms JsProof.Test262.RegExpStrictReset.Ordinary.nonzero_miss
#print axioms JsProof.Test262.RegExpStrictReset.Ordinary.replacement
#print axioms JsProof.Test262.RegExpStrictReset.Ordinary.reuse

end JsProof.Test262.RegExpStrictReset.Ordinary
