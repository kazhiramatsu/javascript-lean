import Test262StringRepeatLoop
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringRepeatLoop.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := StringRepeatLoop.lexAll s | none
  let c ← StringRepeatLoop.parse ts
  return StringRepeatLoop.check c

theorem pair : checked r#"var word='ab';assert.sameValue(word.repeat(1),word);assert.sameValue(word.repeat(2),'abab','first');word='';var i=0;var count=4;while(i<count){word+='ab';i++;}assert.sameValue('ab'.repeat(count),word);"# = some true := by kernel_rfl
theorem empty : checked r#"var word='ab';assert.sameValue(word.repeat(1),word);assert.sameValue(word.repeat(2),'abab','first');word='';var i=0;var count=0;while(i<count){word+='x';i++;}assert.sameValue('xy'.repeat(count),word);"# = some true := by kernel_rfl
theorem singleton : checked r#"var word='ab';assert.sameValue(word.repeat(1),word);assert.sameValue(word.repeat(2),'abab','first');word='';var i=0;var count=1;while(i<count){word+='x';i++;}assert.sameValue('x'.repeat(count),word);"# = some true := by kernel_rfl
theorem lone : checked r#"var word='ab';assert.sameValue(word.repeat(1),word);assert.sameValue(word.repeat(2),'abab','first');word='';var i=0;var count=6;while(i<count){word+='\uD800';i++;}assert.sameValue('\uD800'.repeat(count),word);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.StringRepeatLoop.Ordinary.pair
#print axioms JsProof.Test262.StringRepeatLoop.Ordinary.empty
#print axioms JsProof.Test262.StringRepeatLoop.Ordinary.singleton
#print axioms JsProof.Test262.StringRepeatLoop.Ordinary.lone

end JsProof.Test262.StringRepeatLoop.Ordinary
