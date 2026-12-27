import Test262StringAbrupt
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringAbrupt.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem errors_normal : checked r#"var first={valueOf(){return 1;}}
var second={valueOf(){return 2;}}
var source='q';
try{var answer=source.slice(first,second);throw new Test262Error('missing exception');}catch(problem){if(problem!=='offset'){throw new Test262Error('unexpected '+problem);}}"# = some false := by kernel_rfl

theorem errors_first : checked r#"var first={toString:function(){throw 'query';}}
var second={valueOf:function(){throw 'offset';}}
var source='q';
try{var answer=source.indexOf(first,second);throw new Test262Error('missing exception');}catch(problem){if(problem!=='offset'){throw new Test262Error('unexpected '+problem);}}"# = some false := by kernel_rfl

theorem errors_wrong : checked r#"var first={toString:function(){return 'thirteen';}}
var second={valueOf:function(){throw 'offset';}}
var source='q';
try{var answer=source.lastIndexOf(first,second);throw new Test262Error('missing exception');}catch(problem){if(problem!=='wrong'){throw new Test262Error('unexpected '+problem);}}"# = some false := by kernel_rfl

theorem errors_primitive : checked r#"var first={valueOf(){return {};},toString(){return 1;}}
var second={toString(){throw 'end';}}
var source='q';
try{var answer=source.substring(first,second);throw new Test262Error('missing exception');}catch(problem){if(problem!=='start'){throw new Test262Error('unexpected '+problem);}}"# = some false := by kernel_rfl

end JsProof.Test262.StringAbrupt.Controls

#print axioms JsProof.Test262.StringAbrupt.Controls.errors_normal
#print axioms JsProof.Test262.StringAbrupt.Controls.errors_first
#print axioms JsProof.Test262.StringAbrupt.Controls.errors_wrong
#print axioms JsProof.Test262.StringAbrupt.Controls.errors_primitive
