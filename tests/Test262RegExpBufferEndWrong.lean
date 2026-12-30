import Test262RegExpBufferTable
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpBufferEnd.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpBufferTable.lexAll s | none
  let c ← RegExpBufferTable.parse ts
  return RegExpBufferTable.check .stop c

theorem premature : checked r#"assert(/q\z/um.test("q\n"),"incorrect");"# = some false := by kernel_rfl
theorem foreign : checked r#"assert(/q\Z/u.test("q\n"),"incorrect family");"# = some false := by kernel_rfl

#print axioms JsProof.Test262.RegExpBufferEnd.Wrong.premature
#print axioms JsProof.Test262.RegExpBufferEnd.Wrong.foreign

end JsProof.Test262.RegExpBufferEnd.Wrong
