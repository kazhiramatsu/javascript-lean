import Test262StringPaddingLoop
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringPaddingLoop.Ordinary

private def checked (s : String) : Option Bool := do
  let item ← StringPaddingLoop.line s
  let .direct d := item | none
  return d.success

theorem odd_surrogate : checked r#"assert.sameValue("\uD800a","a".padStart(2,"\uD800\uDC00"));"# = some true := by kernel_rfl
theorem joined : checked r#"assert.sameValue("x8,9","x".padEnd(4,[8,9,7]));"# = some true := by kernel_rfl
theorem empty_hook : checked r#"assert.sameValue("q","q".padEnd(77777,{toString:()=>""}));"# = some true := by kernel_rfl
theorem negative_zero : checked r#"assert.sameValue("x","x".padStart(-0,'q'));"# = some true := by kernel_rfl
theorem spaces : checked r#"assert.sameValue("_   ","_".padEnd(4,undefined));"# = some true := by kernel_rfl
theorem remainder : checked r#"assert.sameValue("abac","c".padStart(4,"ab"));"# = some true := by kernel_rfl

#print axioms JsProof.Test262.StringPaddingLoop.Ordinary.odd_surrogate
#print axioms JsProof.Test262.StringPaddingLoop.Ordinary.joined
#print axioms JsProof.Test262.StringPaddingLoop.Ordinary.empty_hook
#print axioms JsProof.Test262.StringPaddingLoop.Ordinary.negative_zero
#print axioms JsProof.Test262.StringPaddingLoop.Ordinary.spaces
#print axioms JsProof.Test262.StringPaddingLoop.Ordinary.remainder

end JsProof.Test262.StringPaddingLoop.Ordinary
