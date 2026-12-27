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

theorem direct_empty : checked r#"var actual=''.toLowerCase();
var goal='';
if(actual.length!==goal.length){throw new Test262Error('mismatch '+actual.length);}
if(actual.index!==goal.index){throw new Test262Error('mismatch '+actual.index);}
if(actual.input!==goal.input){throw new Test262Error('mismatch '+actual.input);}
if(actual[0]!==goal[0]){throw new Test262Error('expected '+goal[0]+' got '+actual[0]);}"# = some true := by kernel_rfl

theorem direct_upper : checked r#"var actual=''.toUpperCase();
var goal='';
if(actual.length!==goal.length){throw new Test262Error('mismatch '+actual.length);}
if(actual.index!==goal.index){throw new Test262Error('mismatch '+actual.index);}
if(actual.input!==goal.input){throw new Test262Error('mismatch '+actual.input);}
if(actual[0]!==goal[0]){throw new Test262Error('expected '+goal[0]+' got '+actual[0]);}"# = some true := by kernel_rfl

theorem direct_own : checked r#"var actual='Ab'.toLowerCase();
var goal='ay';
if(actual.length!==goal.length){throw new Test262Error('mismatch '+actual.length);}
if(actual.index!==goal.index){throw new Test262Error('mismatch '+actual.index);}
if(actual.input!==goal.input){throw new Test262Error('mismatch '+actual.input);}
if(actual[0]!==goal[0]){throw new Test262Error('expected '+goal[0]+' got '+actual[0]);}"# = some true := by kernel_rfl

theorem direct_pair : checked r#"var actual='\ud83d\ude04'.toLowerCase();
var goal='\ud83d\ude03';
if(actual.length!==goal.length){throw new Test262Error('mismatch '+actual.length);}
if(actual.index!==goal.index){throw new Test262Error('mismatch '+actual.index);}
if(actual.input!==goal.input){throw new Test262Error('mismatch '+actual.input);}
if(actual[0]!==goal[0]){throw new Test262Error('expected '+goal[0]+' got '+actual[0]);}"# = some true := by kernel_rfl

theorem direct_expand : checked r#"var actual='\u00DF'.toUpperCase();
var goal='SS';
if(actual.length!==goal.length){throw new Test262Error('mismatch '+actual.length);}
if(actual.index!==goal.index){throw new Test262Error('mismatch '+actual.index);}
if(actual.input!==goal.input){throw new Test262Error('mismatch '+actual.input);}
if(actual[1]!==goal[1]){throw new Test262Error('expected '+goal[1]+' got '+actual[1]);}"# = some true := by kernel_rfl

theorem direct_beyond : checked r#"var actual='xy'.toLowerCase();
var goal='ef';
if(actual.length!==goal.length){throw new Test262Error('mismatch '+actual.length);}
if(actual.index!==goal.index){throw new Test262Error('mismatch '+actual.index);}
if(actual.input!==goal.input){throw new Test262Error('mismatch '+actual.input);}
if(actual[2]!==goal[2]){throw new Test262Error('expected '+goal[2]+' got '+actual[2]);}"# = some true := by kernel_rfl

end JsProof.Test262.StringCaseProjection.Controls

#print axioms JsProof.Test262.StringCaseProjection.Controls.direct_empty
#print axioms JsProof.Test262.StringCaseProjection.Controls.direct_upper
#print axioms JsProof.Test262.StringCaseProjection.Controls.direct_own
#print axioms JsProof.Test262.StringCaseProjection.Controls.direct_pair
#print axioms JsProof.Test262.StringCaseProjection.Controls.direct_expand
#print axioms JsProof.Test262.StringCaseProjection.Controls.direct_beyond
