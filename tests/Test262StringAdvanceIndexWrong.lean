import Test262StringAdvanceIndex
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringAdvanceIndex.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := StringAdvanceIndex.lexAll s | none
  let c ← StringAdvanceIndex.parse ts
  return StringAdvanceIndex.check c

theorem cut_trail : checked r#"assert.sameValue("\uD83D\uDE00".replace(/\uDE00|/gu, "!"), "!\uD83D!!");"# = some false := by kernel_rfl
theorem drop_last : checked r#"assert.compareArray("Q".match(/Q|/gu), ["Q"]);"# = some false := by kernel_rfl
theorem sticky_error : checked r#"assert.compareArray("\uD83D\uDE00B".split(/\uD83D|B|/u), ["\uDE00", ""]);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.StringAdvanceIndex.Wrong.cut_trail
#print axioms JsProof.Test262.StringAdvanceIndex.Wrong.drop_last
#print axioms JsProof.Test262.StringAdvanceIndex.Wrong.sticky_error

end JsProof.Test262.StringAdvanceIndex.Wrong
