import Test262RegExpBufferTable
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpBufferFinal.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpBufferTable.lexAll s | none
  let c ← RegExpBufferTable.parse ts
  return RegExpBufferTable.check .terminal c

theorem near : checked r#"assert.sameValue(/\Z/v.exec("a\r\n").index,1,"before");"# = some true := by kernel_rfl
theorem inside : checked r#"assert(/\r\Z\n/um.test("\r\n"),"inside");"# = some true := by kernel_rfl

#print axioms JsProof.Test262.RegExpBufferFinal.Ordinary.near
#print axioms JsProof.Test262.RegExpBufferFinal.Ordinary.inside

end JsProof.Test262.RegExpBufferFinal.Ordinary
