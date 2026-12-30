import Test262TemplateLegacyString
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.TemplateLegacyString.Ordinary

private def checked (s : String) : Option Bool := do
  let c ← TemplateLegacyString.read s
  return TemplateLegacyString.check c

theorem octal : checked r#"assert.sameValue(`${'\141'}`, 'a');"# = some true := by kernel_rfl
theorem both_parts : checked r#"assert.sameValue(`[${'\123'}]`, '[S]');"# = some true := by kernel_rfl
theorem remainder : checked r#"assert.sameValue(`${'\478'}`, '\x278');"# = some true := by kernel_rfl
theorem octal_large : checked r#"assert.sameValue(`${'\377'}`, '\u00ff');"# = some true := by kernel_rfl

#print axioms JsProof.Test262.TemplateLegacyString.Ordinary.octal
#print axioms JsProof.Test262.TemplateLegacyString.Ordinary.both_parts
#print axioms JsProof.Test262.TemplateLegacyString.Ordinary.remainder
#print axioms JsProof.Test262.TemplateLegacyString.Ordinary.octal_large

end JsProof.Test262.TemplateLegacyString.Ordinary
