import Test262RegExpSplitInherited
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpSplitInherited.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := RegExpSplitInherited.lexAll s | return false
  return (RegExpSplitInherited.parse ts).isSome

theorem excluded_inverted : admitted r#"Object.defineProperty(Object.prototype,'flags',Object.getOwnPropertyDescriptor(RegExp.prototype,'flags'));delete Object.prototype.flags;let delimiter=/r/i;let list=delimiter[Symbol.split]('R');assert.compareArray(list,["",""]);delete Object.prototype.flags;Object.prototype.flags='';list=delimiter[Symbol.split]('R');assert.compareArray(list,["R"]);"# = false := by kernel_rfl
theorem excluded_no_delete : admitted r#"Object.defineProperty(Object.prototype,'flags',Object.getOwnPropertyDescriptor(RegExp.prototype,'flags'));delete RegExp.prototype.flags;let delimiter=/r/i;let list=delimiter[Symbol.split]('R');assert.compareArray(list,["",""]);Object.prototype.flags='';list=delimiter[Symbol.split]('R');assert.compareArray(list,["R"]);"# = false := by kernel_rfl
theorem excluded_wrong_slot : admitted r#"Object.defineProperty(Object.prototype,'sticky',Object.getOwnPropertyDescriptor(RegExp.prototype,'flags'));delete RegExp.prototype.flags;let delimiter=/r/i;let list=delimiter[Symbol.split]('R');assert.compareArray(list,["",""]);delete Object.prototype.flags;Object.prototype.flags='';list=delimiter[Symbol.split]('R');assert.compareArray(list,["R"]);"# = false := by kernel_rfl
theorem excluded_redeclare : admitted r#"Object.defineProperty(Object.prototype,'flags',Object.getOwnPropertyDescriptor(RegExp.prototype,'flags'));delete RegExp.prototype.flags;let delimiter=/r/i;let delimiter=delimiter[Symbol.split]('R');assert.compareArray(list,["",""]);delete Object.prototype.flags;Object.prototype.flags='';list=delimiter[Symbol.split]('R');assert.compareArray(list,["R"]);"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"Object.defineProperty(Object.prototype,'flags',Object.getOwnPropertyDescriptor(RegExp.prototype,'flags'));delete RegExp.prototype.flags;let delimiter=/r/i;let Object=delimiter[Symbol.split]('R');assert.compareArray(Object,["",""]);delete Object.prototype.flags;Object.prototype.flags='';Object=delimiter[Symbol.split]('R');assert.compareArray(Object,["R"]);"# = false := by kernel_rfl
theorem excluded_extra : admitted r#"Object.defineProperty(Object.prototype,'flags',Object.getOwnPropertyDescriptor(RegExp.prototype,'flags'));delete RegExp.prototype.flags;let delimiter=/r/i;let list=delimiter[Symbol.split]('R');assert.compareArray(list,["",""]);delete Object.prototype.flags;Object.prototype.flags='';list=delimiter[Symbol.split]('R');assert.compareArray(list,["R"]);0;"# = false := by kernel_rfl

#print axioms JsProof.Test262.RegExpSplitInherited.Boundary.excluded_inverted
#print axioms JsProof.Test262.RegExpSplitInherited.Boundary.excluded_no_delete
#print axioms JsProof.Test262.RegExpSplitInherited.Boundary.excluded_wrong_slot
#print axioms JsProof.Test262.RegExpSplitInherited.Boundary.excluded_redeclare
#print axioms JsProof.Test262.RegExpSplitInherited.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpSplitInherited.Boundary.excluded_extra

end JsProof.Test262.RegExpSplitInherited.Boundary
