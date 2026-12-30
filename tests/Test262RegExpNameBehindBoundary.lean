import Test262RegExpNameBehind
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpNameBehind.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := RegExpNameBehind.lexAll s | return false
  return (RegExpNameBehind.parse ts).isSome

theorem excluded_duplicate : admitted r#"assert.compareArray(["right","left"], Object.getOwnPropertyNames(/(?<=(?<right>.)|(?<right>.))/u.exec("R1").groups));"# = false := by kernel_rfl
theorem excluded_flag : admitted r#"assert.sameValue("j", "xxjkQ".match(/(?<=(?<part>\w){2})Q/v).groups.part);"# = false := by kernel_rfl
theorem excluded_nested : admitted r#"assert.compareArray(["X", ""], "dX".match(/(?<x>(?<=\p{L}))X/u));"# = false := by kernel_rfl
theorem excluded_key : admitted r#"assert.compareArray(["right","left"], Object.keys(/(?<=(?<right>.)|(?<left>.))/u.exec("R1").groups));"# = false := by kernel_rfl
theorem excluded_syntax : admitted r#"assert.sameValue("j", "xxjkQ".match(/(?<=(?<1>\w){2})Q/u).groups.part);"# = false := by kernel_rfl
theorem excluded_other : admitted r#"assert.compareArray(["Q", "j"], "xxjkQ".matchAll(/(?<=(?<part>\w){2})Q/));"# = false := by kernel_rfl
theorem excluded_invalid : admitted r#"assert.sameValue("j", "xxjkQ".match(/(?<=(?<part>\w){9,2})Q/u).groups.part);"# = false := by kernel_rfl
theorem excluded_malformed : admitted r#"assert.compareArray(["Q", "j"], "xxjkQ".match(/(?<=(?<part>\w){2})Q/)); running();"# = false := by kernel_rfl

#print axioms JsProof.Test262.RegExpNameBehind.Boundary.excluded_duplicate
#print axioms JsProof.Test262.RegExpNameBehind.Boundary.excluded_flag
#print axioms JsProof.Test262.RegExpNameBehind.Boundary.excluded_nested
#print axioms JsProof.Test262.RegExpNameBehind.Boundary.excluded_key
#print axioms JsProof.Test262.RegExpNameBehind.Boundary.excluded_syntax
#print axioms JsProof.Test262.RegExpNameBehind.Boundary.excluded_other
#print axioms JsProof.Test262.RegExpNameBehind.Boundary.excluded_invalid
#print axioms JsProof.Test262.RegExpNameBehind.Boundary.excluded_malformed

end JsProof.Test262.RegExpNameBehind.Boundary
