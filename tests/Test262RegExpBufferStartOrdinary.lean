import Test262RegExpBufferStart
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpBufferStart.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpBufferStart.lexAll s | none
  let c ← RegExpBufferStart.parse ts
  return RegExpBufferStart.check c

theorem same_holder : checked r#"var re = /\Aq/uy;
re.lastIndex = 2;
assert(!re.test("qqq"),"before");
re.lastIndex = 0;
assert(re.test("qqq"),"after");"# = some true := by kernel_rfl
theorem ahead : checked r#"assert.sameValue(/(?<!\A)p/u.exec("pp").index,1,"second character");"# = some true := by kernel_rfl
theorem one_swap : checked r#"assert.sameValue("q\nq".replace(/\Aq/vmg,"a"),"a\nq","one");"# = some true := by kernel_rfl

#print axioms JsProof.Test262.RegExpBufferStart.Ordinary.same_holder
#print axioms JsProof.Test262.RegExpBufferStart.Ordinary.ahead
#print axioms JsProof.Test262.RegExpBufferStart.Ordinary.one_swap

end JsProof.Test262.RegExpBufferStart.Ordinary
