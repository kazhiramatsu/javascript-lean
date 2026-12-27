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

theorem range_second : checked r#"var first={valueOf(){return {};},toString(){return 1;}}
var second={toString(){throw 'end';}}
var source='q';
try{var answer=source.slice(first,second);throw new Test262Error('missing exception');}catch(problem){if(problem!=='end'){throw new Test262Error('unexpected '+problem);}}"# = some true := by kernel_rfl

theorem range_fresh : checked r#"var first={valueOf(){return {};},toString(){throw 'second';}}
var second={valueOf:function(){throw 'offset';}}
var source='q';
try{var answer=source.substring(first,second);throw new Test262Error('missing exception');}catch(problem){if(problem!=='second'){throw new Test262Error('unexpected '+problem);}}"# = some true := by kernel_rfl

theorem range_first : checked r#"var first={valueOf(){throw 'start';}}
var second={valueOf:function(){throw 'offset';}}
var source='q';
try{var answer=source.slice(first,second);throw new Test262Error('missing exception');}catch(problem){if(problem!=='start'){throw new Test262Error('unexpected '+problem);}}"# = some true := by kernel_rfl

theorem range_reversed : checked r#"var first={valueOf:function(){throw 'offset';}}
var second={valueOf(){throw 'start';}}
var source='a';
try{var answer=source.substring(second,first);throw new Test262Error('missing exception');}catch(problem){if(problem!=='start'){throw new Test262Error('unexpected '+problem);}}"# = some true := by kernel_rfl

end JsProof.Test262.StringAbrupt.Controls

#print axioms JsProof.Test262.StringAbrupt.Controls.range_second
#print axioms JsProof.Test262.StringAbrupt.Controls.range_fresh
#print axioms JsProof.Test262.StringAbrupt.Controls.range_first
#print axioms JsProof.Test262.StringAbrupt.Controls.range_reversed
