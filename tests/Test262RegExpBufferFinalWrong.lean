import Test262RegExpBufferTable
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpBufferFinal.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpBufferTable.lexAll s | none
  let c ← RegExpBufferTable.parse ts
  return RegExpBufferTable.check .terminal c

theorem after : checked r#"assert.sameValue(/\Z/v.exec("a\r\n").index,2,"late");"# = some false := by kernel_rfl
theorem extra_line : checked r#"assert(/q\Z/u.test("q\n\n"),"two");"# = some false := by kernel_rfl

#print axioms JsProof.Test262.RegExpBufferFinal.Wrong.after
#print axioms JsProof.Test262.RegExpBufferFinal.Wrong.extra_line

end JsProof.Test262.RegExpBufferFinal.Wrong
