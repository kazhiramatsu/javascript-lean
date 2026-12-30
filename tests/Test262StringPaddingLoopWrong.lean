import Test262StringPaddingLoop
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringPaddingLoop.Wrong

private def checked (s : String) : Option Bool := do
  let item ← StringPaddingLoop.line s
  let .direct d := item | none
  return d.success

theorem opposite : checked r#"assert.sameValue("abaa","a".padEnd(4,"ab"));"# = some false := by kernel_rfl
theorem empty : checked r#"assert.sameValue("  x","x".padStart(3,''));"# = some false := by kernel_rfl
theorem joined_error : checked r#"assert.sameValue("9,8x","x".padStart(4,[8,9,7]));"# = some false := by kernel_rfl
theorem fraction : checked r#"assert.sameValue("oox","x".padStart(2.6,"o"));"# = some false := by kernel_rfl
theorem broken_surrogate : checked r#"assert.sameValue("\uDC00a","a".padStart(2,"\uD800\uDC00"));"# = some false := by kernel_rfl

#print axioms JsProof.Test262.StringPaddingLoop.Wrong.opposite
#print axioms JsProof.Test262.StringPaddingLoop.Wrong.empty
#print axioms JsProof.Test262.StringPaddingLoop.Wrong.joined_error
#print axioms JsProof.Test262.StringPaddingLoop.Wrong.fraction
#print axioms JsProof.Test262.StringPaddingLoop.Wrong.broken_surrogate

end JsProof.Test262.StringPaddingLoop.Wrong
