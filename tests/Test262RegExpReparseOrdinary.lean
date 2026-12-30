import Test262RegExpReparse
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpReparse.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpReparse.lexAll s | none
  let c ← RegExpReparse.parse ts
  return RegExpReparse.check c

theorem reflag : checked r#"assert.throws(SyntaxError,()=>new RegExp(/\-/ig,"u"));"# = some true := by kernel_rfl
theorem call_legacy : checked r#"assert.throws(SyntaxError,()=>RegExp(/\-/m,"u"));"# = some true := by kernel_rfl

#print axioms JsProof.Test262.RegExpReparse.Ordinary.reflag
#print axioms JsProof.Test262.RegExpReparse.Ordinary.call_legacy

end JsProof.Test262.RegExpReparse.Ordinary
