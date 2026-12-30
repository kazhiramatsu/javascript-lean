import Test262RegExpBufferForms
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpBufferForms.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpBufferForms.lexAll s | none
  let c ← RegExpBufferForms.parse ts
  return RegExpBufferForms.check c

theorem mixed : checked r#"new RegExp("\\Z","uy");/\A/vmi;"# = some true := by kernel_rfl
theorem strict_constructor : checked r#"new RegExp("\\A","vm");new RegExp("\\z","ui");"# = some true := by kernel_rfl

#print axioms JsProof.Test262.RegExpBufferForms.Ordinary.mixed
#print axioms JsProof.Test262.RegExpBufferForms.Ordinary.strict_constructor

end JsProof.Test262.RegExpBufferForms.Ordinary
