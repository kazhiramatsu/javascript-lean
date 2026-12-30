import Test262RegExpStrictReset
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpStrictReset.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := RegExpStrictReset.lexAll s | return false
  return (RegExpStrictReset.parse ts).isSome

theorem excluded_shadow : admitted r#"var data = 'z'; var TypeError = /a/g; Object.defineProperty(TypeError, 'lastIndex', { writable: false }); assert.throws(TypeError, function() { data.replace(TypeError, '!'); }); assert.sameValue(TypeError.lastIndex, 0);"# = false := by kernel_rfl
theorem excluded_readonly : admitted r#"var data = 'axa'; var re = /a/g; Object.defineProperty(re, 'lastIndex', { writable: true, value: 2 }); assert.throws(TypeError, function() { data.replace(re, '!'); }); assert.sameValue(re.lastIndex, 2);"# = false := by kernel_rfl
theorem excluded_late : admitted r#"var data = 'axa'; var re = /a/g; Object.defineProperty(re, 'lastIndex', { writable: false, value: 2 }); assert.throws(TypeError, function() { data.replace(re, '!'); }); assert.sameValue(re.lastIndex, 2); data.match(re);"# = false := by kernel_rfl
theorem excluded_pattern : admitted r#"var data = 'axa'; var re = /a/; Object.defineProperty(re, 'lastIndex', { writable: false, value: 2 }); assert.throws(TypeError, function() { data.replace(re, '!'); }); assert.sameValue(re.lastIndex, 2);"# = false := by kernel_rfl
theorem excluded_thunk : admitted r#"var data = 'axa'; var re = /a/g; Object.defineProperty(re, 'lastIndex', { writable: false, value: 2 }); assert.throws(TypeError, function() { nothing(); data.replace(re, '!'); }); assert.sameValue(re.lastIndex, 2);"# = false := by kernel_rfl
theorem excluded_receiver : admitted r#"var data = 'axa'; var re = /a/g; Object.defineProperty(re, 'lastIndex', { writable: false, value: 2 }); assert.throws(TypeError, function() { re.replace(re, '!'); }); assert.sameValue(re.lastIndex, 2);"# = false := by kernel_rfl
theorem excluded_duplicate : admitted r#"var data = 'axa'; var re = /a/g; Object.defineProperty(re, 'lastIndex', { writable: false, value: 2 }); assert.throws(TypeError, function() { data.replace(re, '!'); }); assert.sameValue(re.lastIndex, 2);var re = /a/g; Object.defineProperty(re, 'lastIndex', { writable: false }); assert.throws(TypeError, function() { data.match(re); });"# = false := by kernel_rfl

#print axioms JsProof.Test262.RegExpStrictReset.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpStrictReset.Boundary.excluded_readonly
#print axioms JsProof.Test262.RegExpStrictReset.Boundary.excluded_late
#print axioms JsProof.Test262.RegExpStrictReset.Boundary.excluded_pattern
#print axioms JsProof.Test262.RegExpStrictReset.Boundary.excluded_thunk
#print axioms JsProof.Test262.RegExpStrictReset.Boundary.excluded_receiver
#print axioms JsProof.Test262.RegExpStrictReset.Boundary.excluded_duplicate

end JsProof.Test262.RegExpStrictReset.Boundary
