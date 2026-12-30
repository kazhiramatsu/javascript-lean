import Test262RegExpCompileCommit
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpCompileCommit.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := RegExpCompileCommit.lexAll s | return false
  return (RegExpCompileCommit.parse ts).isSome

theorem excluded_shadow : admitted r#"var Object=/cat/i;Object.defineProperty(r,"lastIndex",{value:7,writable:false});assert.throws(TypeError,()=>r.compile("p"));assert.sameValue(r.lastIndex,7);assert.sameValue(r.test("p"),true);"# = false := by kernel_rfl
theorem excluded_nontext : admitted r#"var r=/cat/i;Object.defineProperty(r,"lastIndex",{value:7,writable:false});assert.throws(TypeError,()=>r.compile(/p/));assert.sameValue(r.lastIndex,7);assert.sameValue(r.test("p"),true);"# = false := by kernel_rfl
theorem excluded_wrong_receiver : admitted r#"var r=/cat/i;Object.defineProperty(r,"lastIndex",{value:7,writable:false});assert.throws(TypeError,()=>x.compile("p"));assert.sameValue(r.lastIndex,7);assert.sameValue(r.test("p"),true);"# = false := by kernel_rfl
theorem excluded_unlocked : admitted r#"var r=/cat/i;Object.defineProperty(r,"lastIndex",{value:7,writable:true});assert.throws(TypeError,()=>r.compile("p"));assert.sameValue(r.lastIndex,7);assert.sameValue(r.test("p"),true);"# = false := by kernel_rfl
theorem excluded_dynamic : admitted r#"var r=/cat/i;Object.defineProperty(r,"lastIndex",{value:7,writable:false});assert.throws(TypeError,()=>r.compile(make()));assert.sameValue(r.lastIndex,7);assert.sameValue(r.test("p"),true);"# = false := by kernel_rfl
theorem excluded_line : admitted r#"var r=/cat/i;Object.defineProperty(r,"lastIndex",{value:7,writable:false});assert.throws(TypeError,()
=>r.compile("p"));assert.sameValue(r.lastIndex,7);assert.sameValue(r.test("p"),true);"# = false := by kernel_rfl
theorem excluded_unknown : admitted r#"var r=/cat/i;Object.defineProperty(r,"lastIndex",{value:7,writable:false});assert.throws(TypeError,()=>r.compile("p"));assert.sameValue(r.index,7);assert.sameValue(r.test("p"),true);"# = false := by kernel_rfl
theorem excluded_different_error : admitted r#"var r=/cat/i;Object.defineProperty(r,"lastIndex",{value:7,writable:false});assert.throws(SyntaxError,()=>r.compile("p"));assert.sameValue(r.lastIndex,7);assert.sameValue(r.test("p"),true);"# = false := by kernel_rfl

#print axioms JsProof.Test262.RegExpCompileCommit.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpCompileCommit.Boundary.excluded_nontext
#print axioms JsProof.Test262.RegExpCompileCommit.Boundary.excluded_wrong_receiver
#print axioms JsProof.Test262.RegExpCompileCommit.Boundary.excluded_unlocked
#print axioms JsProof.Test262.RegExpCompileCommit.Boundary.excluded_dynamic
#print axioms JsProof.Test262.RegExpCompileCommit.Boundary.excluded_line
#print axioms JsProof.Test262.RegExpCompileCommit.Boundary.excluded_unknown
#print axioms JsProof.Test262.RegExpCompileCommit.Boundary.excluded_different_error

end JsProof.Test262.RegExpCompileCommit.Boundary
