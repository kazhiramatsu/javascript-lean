import Test262RegExpSplitSwap
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpSplitSwap.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpSplitSwap.lexAll s | none
  let c ← RegExpSplitSwap.parse ts
  return RegExpSplitSwap.check c

theorem swapped : checked r#"var e=/v/;var parts=e[Symbol.split]("vkv",{valueOf(){RegExp.prototype.exec=()=>null;return 4;}});assert.sameValue(parts.length,1);"# = some true := by kernel_rfl
theorem limited : checked r#"var e=/v/;var parts=e[Symbol.split]("vkv",{valueOf(){RegExp.prototype.exec=()=>null;return 0;}});assert.sameValue(parts.length,0);"# = some true := by kernel_rfl
theorem wrapped : checked r#"var e=/v/;var parts=e[Symbol.split]("vkv",{valueOf(){RegExp.prototype.exec=()=>null;return 4294967296;}});assert.sameValue(parts.length,0);"# = some true := by kernel_rfl
theorem empty_input : checked r#"var e=/v/g;var parts=e[Symbol.split]("",{valueOf(){RegExp.prototype.exec=()=>null;return 4;}});assert.sameValue(parts.length,1);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.RegExpSplitSwap.Ordinary.swapped
#print axioms JsProof.Test262.RegExpSplitSwap.Ordinary.limited
#print axioms JsProof.Test262.RegExpSplitSwap.Ordinary.wrapped
#print axioms JsProof.Test262.RegExpSplitSwap.Ordinary.empty_input

end JsProof.Test262.RegExpSplitSwap.Ordinary
