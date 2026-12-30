import Test262RegExpSplitInherited
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpSplitInherited.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpSplitInherited.lexAll s | none
  let c ← RegExpSplitInherited.parse ts
  return RegExpSplitInherited.check c

theorem switched : checked r#"Object.defineProperty(Object.prototype,'flags',Object.getOwnPropertyDescriptor(RegExp.prototype,'flags'));delete RegExp.prototype.flags;let delimiter=/r/i;let list=delimiter[Symbol.split]('R');assert.compareArray(list,["",""]);delete Object.prototype.flags;Object.prototype.flags='';list=delimiter[Symbol.split]('R');assert.compareArray(list,["R"]);"# = some true := by kernel_rfl
theorem scan : checked r#"Object.defineProperty(Object.prototype,'flags',Object.getOwnPropertyDescriptor(RegExp.prototype,'flags'));delete RegExp.prototype.flags;let delimiter=/r/i;let list=delimiter[Symbol.split]('zR4r7r2RQ');assert.compareArray(list,["z","4","7","2","Q"]);delete Object.prototype.flags;Object.prototype.flags='';list=delimiter[Symbol.split]('drdR-rsRg');assert.compareArray(list,["d","dR-","sRg"]);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.RegExpSplitInherited.Ordinary.switched
#print axioms JsProof.Test262.RegExpSplitInherited.Ordinary.scan

end JsProof.Test262.RegExpSplitInherited.Ordinary
