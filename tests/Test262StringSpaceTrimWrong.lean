import Test262StringSpaceTrim
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringSpaceTrim.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := StringSpaceTrim.lexAll s | none
  let c ← StringSpaceTrim.parse ts
  return StringSpaceTrim.check c

theorem removed : checked r#"var gap=String.fromCharCode(0x180E);assert.sameValue(gap.trim(),"");"# = some false := by kernel_rfl
theorem missing : checked r#"var gap=String.fromCharCode(0xfeff);assert.sameValue(gap.trim(),"\ufeff");"# = some false := by kernel_rfl
theorem split_interior : checked r#"var gap=String.fromCharCode(32);assert.sameValue(("x"+gap+"y").trim(),"xy");"# = some false := by kernel_rfl

#print axioms JsProof.Test262.StringSpaceTrim.Wrong.removed
#print axioms JsProof.Test262.StringSpaceTrim.Wrong.missing
#print axioms JsProof.Test262.StringSpaceTrim.Wrong.split_interior

end JsProof.Test262.StringSpaceTrim.Wrong
