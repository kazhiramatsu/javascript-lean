import Test262RegExpSplitDeleted
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpSplitDeleted.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := RegExpSplitDeleted.lexAll s | return false
  return (RegExpSplitDeleted.parse ts).isSome

theorem excluded_no_delete : admitted r#"RegExp.prototype.flags;assert.throws(SyntaxError,()=>"uu".split(/z/));"# = false := by kernel_rfl
theorem excluded_wrong_owner : admitted r#"delete RegExp.flags;assert.throws(SyntaxError,()=>"uu".split(/z/));"# = false := by kernel_rfl
theorem excluded_extra : admitted r#"delete RegExp.prototype.flags;assert.throws(SyntaxError,()=>"uu".split(/z/));globalThis.changed=true;"# = false := by kernel_rfl
theorem excluded_sticky : admitted r#"delete RegExp.prototype.flags;assert.throws(SyntaxError,()=>"uu".split(/z/y));"# = false := by kernel_rfl
theorem excluded_missing : admitted r#"delete RegExp.prototype.exec;assert.throws(SyntaxError,()=>"uu".split(/z/));"# = false := by kernel_rfl
theorem excluded_restricted : admitted r#"delete RegExp.prototype.flags;assert.throws(SyntaxError,()
=>"uu".split(/z/));"# = false := by kernel_rfl

#print axioms JsProof.Test262.RegExpSplitDeleted.Boundary.excluded_no_delete
#print axioms JsProof.Test262.RegExpSplitDeleted.Boundary.excluded_wrong_owner
#print axioms JsProof.Test262.RegExpSplitDeleted.Boundary.excluded_extra
#print axioms JsProof.Test262.RegExpSplitDeleted.Boundary.excluded_sticky
#print axioms JsProof.Test262.RegExpSplitDeleted.Boundary.excluded_missing
#print axioms JsProof.Test262.RegExpSplitDeleted.Boundary.excluded_restricted

end JsProof.Test262.RegExpSplitDeleted.Boundary
