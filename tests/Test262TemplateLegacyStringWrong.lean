import Test262TemplateLegacyString
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.TemplateLegacyString.Wrong

private def checked (s : String) : Option Bool := do
  let c ← TemplateLegacyString.read s
  return TemplateLegacyString.check c

theorem wrong : checked r#"assert.sameValue(`${'\151'}`, 'j');"# = some false := by kernel_rfl
theorem stopped : checked r#"assert.sameValue(`${'\412'}`, '!');"# = some false := by kernel_rfl

#print axioms JsProof.Test262.TemplateLegacyString.Wrong.wrong
#print axioms JsProof.Test262.TemplateLegacyString.Wrong.stopped

end JsProof.Test262.TemplateLegacyString.Wrong
