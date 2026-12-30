import Test262StringRepeatLoop
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringRepeatLoop.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := StringRepeatLoop.lexAll s | return false
  return (StringRepeatLoop.parse ts).isSome

theorem excluded_same_var : admitted r#"var word='ab';assert.sameValue(word.repeat(1),word);assert.sameValue(word.repeat(2),'abab','first');word='';var i=0;var i=7;while(i<i){word+='x';i++;}assert.sameValue('x'.repeat(i),word);"# = false := by kernel_rfl
theorem excluded_increment : admitted r#"var word='ab';assert.sameValue(word.repeat(1),word);assert.sameValue(word.repeat(2),'abab','first');word='';var i=0;var count=7;while(i<count){word+='x';count++;}assert.sameValue('x'.repeat(count),word);"# = false := by kernel_rfl
theorem excluded_missing_reset : admitted r#"var word='ab';assert.sameValue(word.repeat(1),word);assert.sameValue(word.repeat(2),'abab','first');var i=0;var count=7;while(i<count){word+='x';i++;}assert.sameValue('x'.repeat(count),word);"# = false := by kernel_rfl
theorem excluded_extra_pass : admitted r#"var word='ab';assert.sameValue(word.repeat(1),word);assert.sameValue(word.repeat(2),'abab','first');word='';var i=0;var count=7;while(i<=count){word+='x';i++;}assert.sameValue('x'.repeat(count),word);"# = false := by kernel_rfl
theorem excluded_new_line : admitted r#"var word='ab';assert.sameValue(word.repeat(1),word);assert.sameValue(word.repeat(2),'abab','first');word='';var i=0;var count=7;while(i<count){word+='x';i
++;}assert.sameValue('x'.repeat(count),word);"# = false := by kernel_rfl
theorem excluded_gap : admitted r#"var word='ab';assert.sameValue(word.repeat(1),word);assert.sameValue(word.repeat(2),'abab','first');word='';var i=0;var count=7;while(i<count){word+='x';i+ +;}assert.sameValue('x'.repeat(count),word);"# = false := by kernel_rfl
theorem excluded_zero : admitted r#"var word='ab';assert.sameValue(word.repeat(1),word);assert.sameValue(word.repeat(2),'abab','first');word='';var i=1;var count=7;while(i<count){word+='x';i++;}assert.sameValue('x'.repeat(count),word);"# = false := by kernel_rfl
theorem excluded_fraction : admitted r#"var word='ab';assert.sameValue(word.repeat(1),word);assert.sameValue(word.repeat(2),'abab','first');word='';var i=0;var count=7.5;while(i<count){word+='x';i++;}assert.sameValue('x'.repeat(count),word);"# = false := by kernel_rfl
theorem excluded_other : admitted r#"var word='ab';assert.sameValue(word.repeat(1),word);assert.sameValue(word.repeat(2),'abab','first');word='';var i=0;var count=7;while(i<count){word+='x';i++;}assert.sameValue('x'.repeat(i),word);"# = false := by kernel_rfl
theorem excluded_unsafe : admitted r#"var word='ab';assert.sameValue(word.repeat(1),word);assert.sameValue(word.repeat(2),'abab','first');word='';var i=0;var count=9007199254740993;while(i<count){word+='x';i++;}assert.sameValue('x'.repeat(count),word);"# = false := by kernel_rfl

#print axioms JsProof.Test262.StringRepeatLoop.Boundary.excluded_same_var
#print axioms JsProof.Test262.StringRepeatLoop.Boundary.excluded_increment
#print axioms JsProof.Test262.StringRepeatLoop.Boundary.excluded_missing_reset
#print axioms JsProof.Test262.StringRepeatLoop.Boundary.excluded_extra_pass
#print axioms JsProof.Test262.StringRepeatLoop.Boundary.excluded_new_line
#print axioms JsProof.Test262.StringRepeatLoop.Boundary.excluded_gap
#print axioms JsProof.Test262.StringRepeatLoop.Boundary.excluded_zero
#print axioms JsProof.Test262.StringRepeatLoop.Boundary.excluded_fraction
#print axioms JsProof.Test262.StringRepeatLoop.Boundary.excluded_other
#print axioms JsProof.Test262.StringRepeatLoop.Boundary.excluded_unsafe

end JsProof.Test262.StringRepeatLoop.Boundary
