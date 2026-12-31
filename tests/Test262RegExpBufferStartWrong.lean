import Test262RegExpBufferStart
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpBufferStart.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpBufferStart.lexAll s | none
  let c ← RegExpBufferStart.parse ts
  return RegExpBufferStart.check c

theorem before_declaration : checked r#"re = /(?<=\Aq)p/vy;
re.lastIndex = 1;
assert(re.test("qp"),"behind");"# = some false := by kernel_rfl
theorem misplaced : checked r#"var re = /(?<=\Aq)p/vy;
re.lastIndex = 1;
assert(re.test("pq"),"behind");"# = some false := by kernel_rfl
theorem overlap : checked r#"assert.sameValue("q\nq".replace(/\Aq/vmg,"a"),"a\na","one");"# = some false := by kernel_rfl

#print axioms JsProof.Test262.RegExpBufferStart.Wrong.before_declaration
#print axioms JsProof.Test262.RegExpBufferStart.Wrong.misplaced
#print axioms JsProof.Test262.RegExpBufferStart.Wrong.overlap

end JsProof.Test262.RegExpBufferStart.Wrong
