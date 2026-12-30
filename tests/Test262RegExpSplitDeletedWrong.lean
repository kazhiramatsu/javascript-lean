import Test262RegExpSplitDeleted
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpSplitDeleted.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpSplitDeleted.lexAll s | none
  let c ← RegExpSplitDeleted.parse ts
  return RegExpSplitDeleted.check c

theorem wrong_first : checked r#"delete RegExp.prototype.flags;assert.throws(TypeError,()=>"xy".split(/y/));"# = some false := by kernel_rfl
theorem wrong_global : checked r#"delete RegExp.prototype.flags;assert.throws(TypeError,()=>"".split(/z/g));"# = some false := by kernel_rfl

#print axioms JsProof.Test262.RegExpSplitDeleted.Wrong.wrong_first
#print axioms JsProof.Test262.RegExpSplitDeleted.Wrong.wrong_global

end JsProof.Test262.RegExpSplitDeleted.Wrong
