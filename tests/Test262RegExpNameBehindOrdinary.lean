import Test262RegExpNameBehind
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpNameBehind.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpNameBehind.lexAll s | none
  let c ← RegExpNameBehind.parse ts
  return RegExpNameBehind.check c

theorem reversed : checked r#"assert.compareArray(["Q", "j"], "xxjkQ".match(/(?<=(?<part>\w){2})Q/));"# = some true := by kernel_rfl
theorem label : checked r#"assert.sameValue("j", "xxjkQ".match(/(?<=(?<part>\w){2})Q/u).groups.part);"# = some true := by kernel_rfl
theorem empty : checked r#"assert.compareArray(["X", ""], "dX".match(/(?<x>(?<=\w))X/u));"# = some true := by kernel_rfl
theorem absent : checked r#"assert.compareArray(["Q", undefined], "9Q".match(/(?<!(?<outer>\d))Q|Q/u));"# = some true := by kernel_rfl
theorem refuses : checked r#"assert.sameValue(null, "xyz".match(/(?<!(?<p>\D){2})z/));"# = some true := by kernel_rfl
theorem ordered : checked r#"assert.compareArray(["right","left"], Object.getOwnPropertyNames(/(?<=(?<right>.)|(?<left>.))/u.exec("R1").groups));"# = some true := by kernel_rfl
theorem greedy : checked r#"assert.sameValue("Z", "ZJQ".match(/(?<=(?<a>\w)+)Q/u).groups.a);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.RegExpNameBehind.Ordinary.reversed
#print axioms JsProof.Test262.RegExpNameBehind.Ordinary.label
#print axioms JsProof.Test262.RegExpNameBehind.Ordinary.empty
#print axioms JsProof.Test262.RegExpNameBehind.Ordinary.absent
#print axioms JsProof.Test262.RegExpNameBehind.Ordinary.refuses
#print axioms JsProof.Test262.RegExpNameBehind.Ordinary.ordered
#print axioms JsProof.Test262.RegExpNameBehind.Ordinary.greedy

end JsProof.Test262.RegExpNameBehind.Ordinary
