import Test262StringUnusedFlags
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringUnusedFlags.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := StringUnusedFlags.lexAll s | none
  let c ← StringUnusedFlags.parse ts
  return StringUnusedFlags.check c

theorem all_occurrences : checked r#"var n=4;var msg="all";var x="bb".replace("b","z","g");assert.sameValue(x,"zz");"# = some false := by kernel_rfl
theorem insensitive : checked r#"var n=2;var msg="upper";var x="xX".search("X","i");assert.sameValue(x,0);"# = some false := by kernel_rfl
theorem unmatched : checked r#"var n=4;var msg="case";var x="xX".match("X","i");assert.sameValue(x.index,0);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.StringUnusedFlags.Wrong.all_occurrences
#print axioms JsProof.Test262.StringUnusedFlags.Wrong.insensitive
#print axioms JsProof.Test262.StringUnusedFlags.Wrong.unmatched

end JsProof.Test262.StringUnusedFlags.Wrong
