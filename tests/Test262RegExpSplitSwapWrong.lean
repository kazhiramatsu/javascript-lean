import Test262RegExpSplitSwap
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpSplitSwap.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpSplitSwap.lexAll s | none
  let c ← RegExpSplitSwap.parse ts
  return RegExpSplitSwap.check c

theorem used_builtin : checked r#"var e=/v/;var parts=e[Symbol.split]("vkv",{valueOf(){RegExp.prototype.exec=()=>null;return 8;}});assert.sameValue(parts.length,3);"# = some false := by kernel_rfl
theorem ignored_limit : checked r#"var e=/v/;var parts=e[Symbol.split]("vkv",{valueOf(){RegExp.prototype.exec=()=>null;return 0;}});assert.sameValue(parts.length,1);"# = some false := by kernel_rfl
theorem no_wrap : checked r#"var e=/v/;var parts=e[Symbol.split]("vkv",{valueOf(){RegExp.prototype.exec=()=>null;return 4294967296;}});assert.sameValue(parts.length,1);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.RegExpSplitSwap.Wrong.used_builtin
#print axioms JsProof.Test262.RegExpSplitSwap.Wrong.ignored_limit
#print axioms JsProof.Test262.RegExpSplitSwap.Wrong.no_wrap

end JsProof.Test262.RegExpSplitSwap.Wrong
