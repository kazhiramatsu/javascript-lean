import Test262StringAdvanceIndex
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringAdvanceIndex.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := StringAdvanceIndex.lexAll s | none
  let c ← StringAdvanceIndex.parse ts
  return StringAdvanceIndex.check c

theorem empty_branch : checked r#"assert.compareArray("\uD83D\uDE00B".match(/\uD83D|B|/gu), ["", "B", ""]);"# = some true := by kernel_rfl
theorem replace_pair : checked r#"assert.sameValue("\uD83D\uDE00B".replace(/\uDE00|B|/gu, "*"), "*\uD83D\uDE00**");"# = some true := by kernel_rfl
theorem sticky_clone : checked r#"assert.compareArray("\uD83D\uDE00B".split(/\uD83D|B|/u), ["\uD83D\uDE00", ""]);"# = some true := by kernel_rfl
theorem capture_pair : checked r#"assert.compareArray("\uD83D\uDE00B".match(/\uD83D\uDE00|B|/ug), ["\uD83D\uDE00", "B", ""]);"# = some true := by kernel_rfl
theorem empty_subject : checked r#"assert.compareArray("".split(/X|/u), []);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.StringAdvanceIndex.Ordinary.empty_branch
#print axioms JsProof.Test262.StringAdvanceIndex.Ordinary.replace_pair
#print axioms JsProof.Test262.StringAdvanceIndex.Ordinary.sticky_clone
#print axioms JsProof.Test262.StringAdvanceIndex.Ordinary.capture_pair
#print axioms JsProof.Test262.StringAdvanceIndex.Ordinary.empty_subject

end JsProof.Test262.StringAdvanceIndex.Ordinary
