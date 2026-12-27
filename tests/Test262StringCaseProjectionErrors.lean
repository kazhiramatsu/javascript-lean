import Test262StringCaseProjection
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringCaseProjection.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem errors_size : checked r#"var actual='ABC'.toLowerCase();
var goal='ab';
if(actual.length!==goal.length){throw new Test262Error('mismatch '+actual.length);}
if(actual.index!==goal.index){throw new Test262Error('mismatch '+actual.index);}
if(actual.input!==goal.input){throw new Test262Error('mismatch '+actual.input);}
if(actual[0]!==goal[0]){throw new Test262Error('expected '+goal[0]+' got '+actual[0]);}"# = some false := by kernel_rfl

theorem errors_unit : checked r#"var actual='ab'.toLowerCase();
var goal='ac';
if(actual.length!==goal.length){throw new Test262Error('mismatch '+actual.length);}
if(actual.index!==goal.index){throw new Test262Error('mismatch '+actual.index);}
if(actual.input!==goal.input){throw new Test262Error('mismatch '+actual.input);}
if(actual[1]!==goal[1]){throw new Test262Error('expected '+goal[1]+' got '+actual[1]);}"# = some false := by kernel_rfl

theorem errors_low : checked r#"var actual='\ud83d\ude04'.toLowerCase();
var goal='\ud83d\ude03';
if(actual.length!==goal.length){throw new Test262Error('mismatch '+actual.length);}
if(actual.index!==goal.index){throw new Test262Error('mismatch '+actual.index);}
if(actual.input!==goal.input){throw new Test262Error('mismatch '+actual.input);}
if(actual[1]!==goal[1]){throw new Test262Error('expected '+goal[1]+' got '+actual[1]);}"# = some false := by kernel_rfl

theorem errors_size_zero : checked r#"var actual=''.toLowerCase();
var goal='a';
if(actual.length!==goal.length){throw new Test262Error('mismatch '+actual.length);}
if(actual.index!==goal.index){throw new Test262Error('mismatch '+actual.index);}
if(actual.input!==goal.input){throw new Test262Error('mismatch '+actual.input);}
if(actual[0]!==goal[0]){throw new Test262Error('expected '+goal[0]+' got '+actual[0]);}"# = some false := by kernel_rfl

end JsProof.Test262.StringCaseProjection.Controls

#print axioms JsProof.Test262.StringCaseProjection.Controls.errors_size
#print axioms JsProof.Test262.StringCaseProjection.Controls.errors_unit
#print axioms JsProof.Test262.StringCaseProjection.Controls.errors_low
#print axioms JsProof.Test262.StringCaseProjection.Controls.errors_size_zero
