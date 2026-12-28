import Test262RegExpSeries
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpSeries.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem empty_plain : checked r#"var cursor=/m/g;var taken=false;var entry={length:1,0:{toString:function(){return '';},valueOf:function(){throw new Test262Error('skip');}},index:0};cursor.exec=function(){if(taken){return null;}taken=true;return entry;};assert.sameValue(cursor[Symbol.replace]('','q'),'q');assert.sameValue(cursor.lastIndex,1);"# = some true := by kernel_rfl

theorem empty_index : checked r#"var cursor=/m/g;var taken=false;var pos={valueOf:function(){return 3.8;}};var entry={length:1,0:{toString:function(){return '';},valueOf:function(){throw new Test262Error('skip');}},index:0};cursor.exec=function(){if(taken){return null;}cursor.lastIndex=pos;taken=true;return entry;};assert.sameValue(cursor[Symbol.replace]('','q'),'q');assert.sameValue(cursor.lastIndex,4);"# = some true := by kernel_rfl

theorem empty_inf : checked r#"var cursor=/m/g;var taken=false;var pos={valueOf:function(){return Infinity;}};var entry={length:1,0:{toString:function(){return '';},valueOf:function(){throw new Test262Error('skip');}},index:0};cursor.exec=function(){if(taken){return null;}cursor.lastIndex=pos;taken=true;return entry;};assert.sameValue(cursor[Symbol.replace]('','q'),'q');assert.sameValue(cursor.lastIndex,9007199254740992);"# = some true := by kernel_rfl

theorem empty_error : checked r#"var cursor=/m/g;var taken=false;var pos={valueOf:function(){throw new Test262Error();}};var entry={length:1,0:{toString:function(){return '';},valueOf:function(){throw new Test262Error('skip');}},index:0};cursor.exec=function(){if(taken){return null;}cursor.lastIndex=pos;taken=true;return entry;};assert.throws(Test262Error,function(){cursor[Symbol.replace]('','q');});"# = some true := by kernel_rfl

end JsProof.Test262.RegExpSeries.Controls

#print axioms JsProof.Test262.RegExpSeries.Controls.empty_plain
#print axioms JsProof.Test262.RegExpSeries.Controls.empty_index
#print axioms JsProof.Test262.RegExpSeries.Controls.empty_inf
#print axioms JsProof.Test262.RegExpSeries.Controls.empty_error
