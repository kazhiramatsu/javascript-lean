import Test262RegExpBufferForms
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpBufferForms.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpBufferForms.lexAll s | none
  let c ← RegExpBufferForms.parse ts
  return RegExpBufferForms.check c

theorem empty_tail : checked r#"/\z/uv;"# = some false := by kernel_rfl
theorem legacy : checked r#"new RegExp("\\Z","m");"# = some false := by kernel_rfl

#print axioms JsProof.Test262.RegExpBufferForms.Wrong.empty_tail
#print axioms JsProof.Test262.RegExpBufferForms.Wrong.legacy

end JsProof.Test262.RegExpBufferForms.Wrong
