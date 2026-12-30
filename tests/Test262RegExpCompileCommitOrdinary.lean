import Test262RegExpCompileCommit
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpCompileCommit.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpCompileCommit.lexAll s | none
  let c ← RegExpCompileCommit.parse ts
  return RegExpCompileCommit.check c

theorem order : checked r#"var r=/cat/i;Object.defineProperty(r,"lastIndex",{value:7,writable:false});assert.sameValue(r.test("CAT"),true);assert.throws(TypeError,()=>r.compile("bird"));assert.sameValue(r.ignoreCase,false);assert.sameValue(r.test("cat"),false);assert.sameValue(r.test("bird"),true);assert.throws(TypeError,()=>r.compile("^lion","m"));assert.sameValue(Object.getOwnPropertyDescriptor(r,"lastIndex").writable,false);assert.sameValue(r.multiline,true);assert.sameValue(r.test("yyyyyyyyyyyyyyyyyyyyyyyyy\nlion"),true);assert.sameValue(r.test("ylion"),false);assert.sameValue(r.lastIndex,7);"# = some true := by kernel_rfl
theorem zero : checked r#"var r=/cat/i;Object.defineProperty(r,"lastIndex",{value:0,writable:false});assert.throws(TypeError,()=>r.compile("rose","i"));assert.sameValue(Object.getOwnPropertyDescriptor(r,"lastIndex").writable,false);assert.sameValue(r.test("ROSE"),true);assert.sameValue(r.lastIndex,0);"# = some true := by kernel_rfl
theorem flags : checked r#"var r=/cat/i;Object.defineProperty(r,"lastIndex",{value:7,writable:false});assert.sameValue(r.global,false);assert.sameValue(r.unicode,false);assert.throws(TypeError,()=>r.compile("day","im"));assert.sameValue(r.sticky,false);assert.sameValue(r.ignoreCase,true);assert.sameValue(r.multiline,true);"# = some true := by kernel_rfl
theorem omitted : checked r#"var r=/cat/i;Object.defineProperty(r,"lastIndex",{value:7,writable:false});assert.throws(TypeError,()=>r.compile("p"));assert.sameValue(r.lastIndex,7);assert.sameValue(r.test("p"),true);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.RegExpCompileCommit.Ordinary.order
#print axioms JsProof.Test262.RegExpCompileCommit.Ordinary.zero
#print axioms JsProof.Test262.RegExpCompileCommit.Ordinary.flags
#print axioms JsProof.Test262.RegExpCompileCommit.Ordinary.omitted

end JsProof.Test262.RegExpCompileCommit.Ordinary
