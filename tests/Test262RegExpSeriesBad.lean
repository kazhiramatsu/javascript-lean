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

theorem bad_overlap : checked r#"var cursor=/m/g;var hits=0;cursor.exec=function(){hits+=1;if(hits===1){return {length:1,index:2,0:7};} else if(hits===2){return {length:1,index:0,0:7};}return null;};assert.sameValue(cursor[Symbol.replace]('pqrs','#'),'pq##s');assert.sameValue(hits,3);"# = some false := by kernel_rfl

theorem bad_calls : checked r#"var cursor=/m/g;var hits=0;cursor.exec=function(){hits+=1;if(hits===1){return {length:1,index:0,0:7};} else if(hits===2){return {length:1,index:3,0:7};}return null;};assert.sameValue(cursor[Symbol.replace]('pqrs','#'),'#qr#');assert.sameValue(hits,2);"# = some false := by kernel_rfl

theorem bad_last : checked r#"var cursor=/m/g;var taken=false;var entry={length:1,0:{toString:function(){return '';},valueOf:function(){throw new Test262Error('skip');}},index:0};cursor.exec=function(){if(taken){return null;}taken=true;return entry;};assert.sameValue(cursor[Symbol.replace]('','q'),'q');assert.sameValue(cursor.lastIndex,0);"# = some false := by kernel_rfl

theorem bad_index : checked r#"var cursor=/m/g;var taken=false;var pos={valueOf:function(){return 3.8;}};var entry={length:1,0:{toString:function(){return '';},valueOf:function(){throw new Test262Error('skip');}},index:0};cursor.exec=function(){if(taken){return null;}cursor.lastIndex=pos;taken=true;return entry;};assert.sameValue(cursor[Symbol.replace]('','q'),'q');assert.sameValue(cursor.lastIndex,3);"# = some false := by kernel_rfl

end JsProof.Test262.RegExpSeries.Controls

#print axioms JsProof.Test262.RegExpSeries.Controls.bad_overlap
#print axioms JsProof.Test262.RegExpSeries.Controls.bad_calls
#print axioms JsProof.Test262.RegExpSeries.Controls.bad_last
#print axioms JsProof.Test262.RegExpSeries.Controls.bad_index
