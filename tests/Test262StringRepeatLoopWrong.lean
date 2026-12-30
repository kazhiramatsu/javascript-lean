import Test262StringRepeatLoop
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringRepeatLoop.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := StringRepeatLoop.lexAll s | none
  let c ← StringRepeatLoop.parse ts
  return StringRepeatLoop.check c

theorem mismatch : checked r#"var word='ab';assert.sameValue(word.repeat(1),word);assert.sameValue(word.repeat(2),'abab','first');word='';var i=0;var count=2;while(i<count){word+='x';i++;}assert.sameValue('y'.repeat(count),word);"# = some false := by kernel_rfl
theorem width : checked r#"var word='ab';assert.sameValue(word.repeat(1),word);assert.sameValue(word.repeat(2),'abab','first');word='';var i=0;var count=3;while(i<count){word+='x';i++;}assert.sameValue('xx'.repeat(count),word);"# = some false := by kernel_rfl
theorem before_reset : checked r#"var word='ab';assert.sameValue(word.repeat(1),word);assert.sameValue(word.repeat(2),'ba','first');word='';var i=0;var count=0;while(i<count){word+='x';i++;}assert.sameValue('x'.repeat(count),word);"# = some false := by kernel_rfl
theorem wrong_self : checked r#"var word='ab';assert.sameValue(word.repeat(2),word);assert.sameValue(word.repeat(2),'abab','first');word='';var i=0;var count=3;while(i<count){word+='x';i++;}assert.sameValue('x'.repeat(count),word);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.StringRepeatLoop.Wrong.mismatch
#print axioms JsProof.Test262.StringRepeatLoop.Wrong.width
#print axioms JsProof.Test262.StringRepeatLoop.Wrong.before_reset
#print axioms JsProof.Test262.StringRepeatLoop.Wrong.wrong_self

end JsProof.Test262.StringRepeatLoop.Wrong
