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

theorem search_first : checked r#"var first={toString:function(){throw 'query';}}
var second={valueOf:function(){throw 'offset';}}
var source='q';
try{var answer=source.indexOf(first,second);throw new Test262Error('missing exception');}catch(problem){if(problem!=='query'){throw new Test262Error('unexpected '+problem);}}"# = some true := by kernel_rfl

theorem search_oversize : checked r#"var first={toString:function(){return 'thirteen';}}
var second={valueOf:function(){throw 'offset';}}
var source='q';
try{var answer=source.lastIndexOf(first,second);throw new Test262Error('missing exception');}catch(problem){if(problem!=='offset'){throw new Test262Error('unexpected '+problem);}}"# = some true := by kernel_rfl

theorem search_number : checked r#"var first={toString:function(){throw 'query';}}
var second={valueOf:function(){throw 'offset';}}
var source=new Number(41.75);
Number.prototype.indexOf=String.prototype.indexOf;
try{var answer=source.indexOf(first,second);throw new Test262Error('missing exception');}catch(problem){if(problem!=='query'){throw new Test262Error('unexpected '+problem);}}"# = some true := by kernel_rfl

theorem search_primitive : checked r#"var first={[Symbol.toPrimitive](){throw 'token';},toString:function(){throw 'query';}}
var second={valueOf:function(){throw 'offset';}}
var source='q';
try{var answer=source.lastIndexOf(first,second);throw new Test262Error('missing exception');}catch(problem){if(problem!=='token'){throw new Test262Error('unexpected '+problem);}}"# = some true := by kernel_rfl

theorem search_wrapped : checked r#"var first={toString:function(){return 'thirteen';}}
var second={valueOf(){return {};},toString(){throw 'second';}}
var source=new String('longer');
try{var answer=source.indexOf(first,second);throw new Test262Error('missing exception');}catch(problem){if(problem!=='second'){throw new Test262Error('unexpected '+problem);}}"# = some true := by kernel_rfl

theorem search_receiver : checked r#"var first={toString:function(){throw 'query';}}
var second={valueOf:function(){throw 'offset';}}
var source={toString(){throw 'rx';}};
source.indexOf=String.prototype.indexOf;
try{var answer=source.indexOf(first,second);throw new Test262Error('missing exception');}catch(problem){if(problem!=='rx'){throw new Test262Error('unexpected '+problem);}}"# = some true := by kernel_rfl

end JsProof.Test262.StringAbrupt.Controls

#print axioms JsProof.Test262.StringAbrupt.Controls.search_first
#print axioms JsProof.Test262.StringAbrupt.Controls.search_oversize
#print axioms JsProof.Test262.StringAbrupt.Controls.search_number
#print axioms JsProof.Test262.StringAbrupt.Controls.search_primitive
#print axioms JsProof.Test262.StringAbrupt.Controls.search_wrapped
#print axioms JsProof.Test262.StringAbrupt.Controls.search_receiver
