import Test262RegExpCompileCommit
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpCompileCommit.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpCompileCommit.lexAll s | none
  let c ← RegExpCompileCommit.parse ts
  return RegExpCompileCommit.check c

theorem reset : checked r#"var r=/cat/i;Object.defineProperty(r,"lastIndex",{value:7,writable:false});assert.throws(TypeError,()=>r.compile("p"));assert.sameValue(r.lastIndex,0);assert.sameValue(r.test("p"),true);"# = some false := by kernel_rfl
theorem old_matcher : checked r#"var r=/cat/i;Object.defineProperty(r,"lastIndex",{value:7,writable:false});assert.throws(TypeError,()=>r.compile("p"));assert.sameValue(r.lastIndex,7);assert.sameValue(r.test("p"),false);"# = some false := by kernel_rfl
theorem unlocked : checked r#"var r=/cat/i;Object.defineProperty(r,"lastIndex",{value:7,writable:false});assert.throws(TypeError,()=>r.compile("rose","i"));assert.sameValue(Object.getOwnPropertyDescriptor(r,"lastIndex").writable,true);assert.sameValue(r.test("ROSE"),true);assert.sameValue(r.lastIndex,7);"# = some false := by kernel_rfl
theorem old_flags : checked r#"var r=/cat/i;Object.defineProperty(r,"lastIndex",{value:7,writable:false});assert.sameValue(r.global,false);assert.sameValue(r.unicode,false);assert.throws(TypeError,()=>r.compile("day","im"));assert.sameValue(r.sticky,false);assert.sameValue(r.ignoreCase,false);assert.sameValue(r.multiline,true);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.RegExpCompileCommit.Wrong.reset
#print axioms JsProof.Test262.RegExpCompileCommit.Wrong.old_matcher
#print axioms JsProof.Test262.RegExpCompileCommit.Wrong.unlocked
#print axioms JsProof.Test262.RegExpCompileCommit.Wrong.old_flags

end JsProof.Test262.RegExpCompileCommit.Wrong
