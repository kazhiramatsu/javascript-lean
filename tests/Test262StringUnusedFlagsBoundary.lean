import Test262StringUnusedFlags
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringUnusedFlags.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := StringUnusedFlags.lexAll s | return false
  return (StringUnusedFlags.parse ts).isSome

theorem excluded_flagCall : admitted r#"var n=2;var msg="head";var x="xx".match("x",get());assert.sameValue(x.index,0);"# = false := by kernel_rfl
theorem excluded_pattern : admitted r#"var n=2;var msg="head";var x="xx".match(".","i");assert.sameValue(x.index,0);"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"var assert=2;var msg="head";var x="xx".match("x","i");assert.sameValue(x.index,0);"# = false := by kernel_rfl
theorem excluded_alias : admitted r#"var x=2;var msg="head";var x="xx".match("x","i");assert.sameValue(x.index,0);"# = false := by kernel_rfl
theorem excluded_unread : admitted r#"var n=2;var msg="head";var x="xx".match("x","i");assert.sameValue(n.index,0);"# = false := by kernel_rfl
theorem excluded_more : admitted r#"var n=2;var msg="head";var x="xx".match("x","i");assert.sameValue(x.index,0);x[0]=4;"# = false := by kernel_rfl

#print axioms JsProof.Test262.StringUnusedFlags.Boundary.excluded_flagCall
#print axioms JsProof.Test262.StringUnusedFlags.Boundary.excluded_pattern
#print axioms JsProof.Test262.StringUnusedFlags.Boundary.excluded_shadow
#print axioms JsProof.Test262.StringUnusedFlags.Boundary.excluded_alias
#print axioms JsProof.Test262.StringUnusedFlags.Boundary.excluded_unread
#print axioms JsProof.Test262.StringUnusedFlags.Boundary.excluded_more

end JsProof.Test262.StringUnusedFlags.Boundary
