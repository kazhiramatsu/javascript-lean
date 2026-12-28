import Test262RegExpSeries
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpSeries.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_wrong : accepted "var cursor=/m/g;var hits=0;cursor.exec=function(){hits+=1;if(other===1){return {length:1,index:0,0:7};} else if(hits===2){return {length:1,index:1,0:7};}return null;};assert.sameValue(cursor[Symbol.replace]('pqrs','#'),'##rs');assert.sameValue(hits,3);" = false := by kernel_rfl

theorem excluded_compare : accepted "var cursor=/m/g;var hits=0;cursor.exec=function(){hits+=1;if(hits==1){return {length:1,index:0,0:7};} else if(hits===2){return {length:1,index:1,0:7};}return null;};assert.sameValue(cursor[Symbol.replace]('pqrs','#'),'##rs');assert.sameValue(hits,3);" = false := by kernel_rfl

theorem excluded_effect : accepted "var cursor=/m/g;var hits=0;cursor.exec=function(){hits+=1;if(hits===1){hits+=1;return {length:1,index:0,0:7};} else if(hits===2){return {length:1,index:1,0:7};}return null;};assert.sameValue(cursor[Symbol.replace]('pqrs','#'),'##rs');assert.sameValue(hits,3);" = false := by kernel_rfl

theorem excluded_proto : accepted "var cursor=/m/g;var hits=0;cursor.exec=function(){hits+=1;if(hits===1){return {length:1,__proto__:0,0:7};} else if(hits===2){return {length:1,index:1,0:7};}return null;};assert.sameValue(cursor[Symbol.replace]('pqrs','#'),'##rs');assert.sameValue(hits,3);" = false := by kernel_rfl

theorem excluded_end : accepted "var cursor=/m/g;var hits=0;cursor.exec=function(){hits+=1;if(hits===1){return {length:1,index:0,0:7};} else if(hits===2){return {length:1,index:1,0:7};}return 42;};assert.sameValue(cursor[Symbol.replace]('pqrs','#'),'##rs');assert.sameValue(hits,3);" = false := by kernel_rfl

theorem excluded_capture : accepted "var cursor=/m/g;var taken=false;var pos={valueOf:function(){return 3;}};var entry={length:1,0:{toString:function(){return '';},valueOf:function(){throw new Test262Error('skip');}},index:0};cursor.exec=function(){if(taken){return null;}cursor.lastIndex=pos;taken=true;return missing;};assert.sameValue(cursor[Symbol.replace]('','q'),'q');assert.sameValue(cursor.lastIndex,4);" = false := by kernel_rfl

theorem excluded_target : accepted "var cursor=/m/g;var taken=false;var pos={valueOf:function(){return 3;}};var entry={length:1,0:{toString:function(){return '';},valueOf:function(){throw new Test262Error('skip');}},index:0};cursor.exec=function(){if(taken){return null;}cursor.lastIndex=other;taken=true;return entry;};assert.sameValue(cursor[Symbol.replace]('','q'),'q');assert.sameValue(cursor.lastIndex,4);" = false := by kernel_rfl

theorem excluded_shadow : accepted "var cursor=/m/g;var taken=false;var pos={valueOf:function(){return 3;}};var pos={length:1,0:{toString:function(){return '';},valueOf:function(){throw new Test262Error('skip');}},index:0};cursor.exec=function(){if(taken){return null;}cursor.lastIndex=pos;taken=true;return pos;};assert.sameValue(cursor[Symbol.replace]('','q'),'q');assert.sameValue(cursor.lastIndex,4);" = false := by kernel_rfl

theorem excluded_optional : accepted "var cursor=/m/g;var taken=false;var pos={valueOf:function(){return Math.pow(2,54);}};var entry={length:1,0:{toString:function(){return '';},valueOf:function(){throw new Test262Error('skip');}},index:0};cursor.exec=function(){if(taken){return null;}cursor.lastIndex=pos;taken=true;return entry;};assert.sameValue(cursor[Symbol.replace]('','q'),'q');assert.sameValue(cursor.lastIndex,4);" = false := by kernel_rfl

theorem excluded_extra : accepted "var cursor=/m/g;var hits=0;cursor.exec=function(){hits+=1;if(hits===1){return {length:1,index:0,0:7};} else if(hits===2){return {length:1,index:1,0:7};}return null;};assert.sameValue(cursor[Symbol.replace]('pqrs','#'),'##rs');assert.sameValue(hits,3);hits=0;" = false := by kernel_rfl

end JsProof.Test262.RegExpSeries.Boundary

#print axioms JsProof.Test262.RegExpSeries.Boundary.excluded_wrong
#print axioms JsProof.Test262.RegExpSeries.Boundary.excluded_compare
#print axioms JsProof.Test262.RegExpSeries.Boundary.excluded_effect
#print axioms JsProof.Test262.RegExpSeries.Boundary.excluded_proto
#print axioms JsProof.Test262.RegExpSeries.Boundary.excluded_end
#print axioms JsProof.Test262.RegExpSeries.Boundary.excluded_capture
#print axioms JsProof.Test262.RegExpSeries.Boundary.excluded_target
#print axioms JsProof.Test262.RegExpSeries.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpSeries.Boundary.excluded_optional
#print axioms JsProof.Test262.RegExpSeries.Boundary.excluded_extra
