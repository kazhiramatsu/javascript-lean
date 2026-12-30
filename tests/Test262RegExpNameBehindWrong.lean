import Test262RegExpNameBehind
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpNameBehind.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpNameBehind.lexAll s | none
  let c ← RegExpNameBehind.parse ts
  return RegExpNameBehind.check c

theorem forward : checked r#"assert.compareArray(["Q", "k"], "xxjkQ".match(/(?<=(?<part>\w){2})Q/));"# = some false := by kernel_rfl
theorem missing : checked r#"assert.sameValue("x", "xxjkQ".match(/(?<=(?<part>\w){2})Q/u).groups.part);"# = some false := by kernel_rfl
theorem order : checked r#"assert.compareArray(["left","right"], Object.getOwnPropertyNames(/(?<=(?<right>.)|(?<left>.))/u.exec("R1").groups));"# = some false := by kernel_rfl
theorem empty_absent : checked r#"assert.compareArray(["Q", ""], "9Q".match(/(?<!(?<outer>\d))Q|Q/u));"# = some false := by kernel_rfl
theorem opposite : checked r#"assert.sameValue(null, "xyz".match(/(?<=(?<p>\D){2})z/));"# = some false := by kernel_rfl

#print axioms JsProof.Test262.RegExpNameBehind.Wrong.forward
#print axioms JsProof.Test262.RegExpNameBehind.Wrong.missing
#print axioms JsProof.Test262.RegExpNameBehind.Wrong.order
#print axioms JsProof.Test262.RegExpNameBehind.Wrong.empty_absent
#print axioms JsProof.Test262.RegExpNameBehind.Wrong.opposite

end JsProof.Test262.RegExpNameBehind.Wrong
