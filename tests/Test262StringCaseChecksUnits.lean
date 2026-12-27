import Test262StringCaseChecks
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringCaseChecks.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem units_astral : checked r#"var input={toString:function(){return 'a𝓑';}};
var actual=new String(input).toUpperCase();
var goal='A𝓑';
if(actual.length!==goal.length){throw new Test262Error('mismatch '+actual.length);}
if(actual.index!==goal.index){throw new Test262Error('mismatch '+actual.index);}
if(actual.input!==goal.input){throw new Test262Error('mismatch '+actual.input);}
for(var i=0;i<goal.length;i++){if(actual[i]!==goal[i]){throw new Test262Error('unit '+i+' expected '+goal[i]+' found '+actual[i]);}}"# = some true := by kernel_rfl

theorem units_fallback : checked r#"var input={valueOf:function(){},toString:void 0};
var actual=new String(input).toUpperCase();
var goal='UNDEFINED';
if(actual.length!==goal.length){throw new Test262Error('mismatch '+actual.length);}
if(actual.index!==goal.index){throw new Test262Error('mismatch '+actual.index);}
if(actual.input!==goal.input){throw new Test262Error('mismatch '+actual.input);}
for(var i=0;i<goal.length;i++){if(actual[i]!==goal[i]){throw new Test262Error('unit '+i+' expected '+goal[i]+' found '+actual[i]);}}"# = some true := by kernel_rfl

theorem units_empty : checked r#"var input={toString:function(){return '';}};
var actual=new String(input).toLowerCase();
var goal='';
if(actual.length!==goal.length){throw new Test262Error('mismatch '+actual.length);}
if(actual.index!==goal.index){throw new Test262Error('mismatch '+actual.index);}
if(actual.input!==goal.input){throw new Test262Error('mismatch '+actual.input);}
for(var i=0;i<goal.length;i++){if(actual[i]!==goal[i]){throw new Test262Error('unit '+i+' expected '+goal[i]+' found '+actual[i]);}}"# = some true := by kernel_rfl

theorem units_expansion : checked r#"var input={toString:function(){return 'ß';}};
var actual=new String(input).toUpperCase();
var goal='SS';
if(actual.length!==goal.length){throw new Test262Error('mismatch '+actual.length);}
if(actual.index!==goal.index){throw new Test262Error('mismatch '+actual.index);}
if(actual.input!==goal.input){throw new Test262Error('mismatch '+actual.input);}
for(var i=0;i<goal.length;i++){if(actual[i]!==goal[i]){throw new Test262Error('unit '+i+' expected '+goal[i]+' found '+actual[i]);}}"# = some true := by kernel_rfl

theorem units_wrong_size : checked r#"var input={toString:function(){return 'ß';}};
var actual=new String(input).toUpperCase();
var goal='S';
if(actual.length!==goal.length){throw new Test262Error('mismatch '+actual.length);}
if(actual.index!==goal.index){throw new Test262Error('mismatch '+actual.index);}
if(actual.input!==goal.input){throw new Test262Error('mismatch '+actual.input);}
for(var i=0;i<goal.length;i++){if(actual[i]!==goal[i]){throw new Test262Error('unit '+i+' expected '+goal[i]+' found '+actual[i]);}}"# = some false := by kernel_rfl

theorem units_wrong_text : checked r#"var input={toString:function(){return 'M';}};
var actual=new String(input).toLowerCase();
var goal='x';
if(actual.length!==goal.length){throw new Test262Error('mismatch '+actual.length);}
if(actual.index!==goal.index){throw new Test262Error('mismatch '+actual.index);}
if(actual.input!==goal.input){throw new Test262Error('mismatch '+actual.input);}
for(var i=0;i<goal.length;i++){if(actual[i]!==goal[i]){throw new Test262Error('unit '+i+' expected '+goal[i]+' found '+actual[i]);}}"# = some false := by kernel_rfl

theorem units_wrong_surrogate : checked r#"var input={toString:function(){return '😆';}};
var actual=new String(input).toLowerCase();
var goal='😄';
if(actual.length!==goal.length){throw new Test262Error('mismatch '+actual.length);}
if(actual.index!==goal.index){throw new Test262Error('mismatch '+actual.index);}
if(actual.input!==goal.input){throw new Test262Error('mismatch '+actual.input);}
for(var i=0;i<goal.length;i++){if(actual[i]!==goal[i]){throw new Test262Error('unit '+i+' expected '+goal[i]+' found '+actual[i]);}}"# = some false := by kernel_rfl

end JsProof.Test262.StringCaseChecks.Controls

#print axioms JsProof.Test262.StringCaseChecks.Controls.units_astral
#print axioms JsProof.Test262.StringCaseChecks.Controls.units_fallback
#print axioms JsProof.Test262.StringCaseChecks.Controls.units_empty
#print axioms JsProof.Test262.StringCaseChecks.Controls.units_expansion
#print axioms JsProof.Test262.StringCaseChecks.Controls.units_wrong_size
#print axioms JsProof.Test262.StringCaseChecks.Controls.units_wrong_text
#print axioms JsProof.Test262.StringCaseChecks.Controls.units_wrong_surrogate
