import Test262RegExpSplitInherited
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpSplitInherited.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpSplitInherited.lexAll s | none
  let c ← RegExpSplitInherited.parse ts
  return RegExpSplitInherited.check c

theorem stale : checked r#"Object.defineProperty(Object.prototype,'flags',Object.getOwnPropertyDescriptor(RegExp.prototype,'flags'));delete RegExp.prototype.flags;let delimiter=/r/i;let list=delimiter[Symbol.split]('r');assert.compareArray(list,["",""]);delete Object.prototype.flags;Object.prototype.flags='';list=delimiter[Symbol.split]('R');assert.compareArray(list,["",""]);"# = some false := by kernel_rfl
theorem early : checked r#"Object.defineProperty(Object.prototype,'flags',Object.getOwnPropertyDescriptor(RegExp.prototype,'flags'));delete RegExp.prototype.flags;let delimiter=/r/i;let list=delimiter[Symbol.split]('R');assert.compareArray(list,["R"]);delete Object.prototype.flags;Object.prototype.flags='';list=delimiter[Symbol.split]('r');assert.compareArray(list,["",""]);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.RegExpSplitInherited.Wrong.stale
#print axioms JsProof.Test262.RegExpSplitInherited.Wrong.early

end JsProof.Test262.RegExpSplitInherited.Wrong
