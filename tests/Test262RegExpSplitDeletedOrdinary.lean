import Test262RegExpSplitDeleted
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpSplitDeleted.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpSplitDeleted.lexAll s | none
  let c ← RegExpSplitDeleted.parse ts
  return RegExpSplitDeleted.check c

theorem other : checked r#"delete RegExp.prototype.flags;assert.throws(SyntaxError,()=>"zz".split(/q/));"# = some true := by kernel_rfl
theorem global_rx : checked r#"delete RegExp.prototype.flags;assert.throws(SyntaxError,()=>"xyy".split(/y/g));"# = some true := by kernel_rfl
theorem empty_input : checked r#"delete RegExp.prototype.flags;assert.throws(SyntaxError,()=>"".split(/x/));"# = some true := by kernel_rfl

#print axioms JsProof.Test262.RegExpSplitDeleted.Ordinary.other
#print axioms JsProof.Test262.RegExpSplitDeleted.Ordinary.global_rx
#print axioms JsProof.Test262.RegExpSplitDeleted.Ordinary.empty_input

end JsProof.Test262.RegExpSplitDeleted.Ordinary
