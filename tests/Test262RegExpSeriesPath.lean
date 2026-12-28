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

theorem path_overlap : checked r#"var cursor=/m/g;var hits=0;cursor.exec=function(){hits+=1;if(hits===1){return {length:1,index:2,0:7};} else if(hits===2){return {length:1,index:0,0:7};}return null;};assert.sameValue(cursor[Symbol.replace]('pqrs','#'),'pq#s');assert.sameValue(hits,3);"# = some true := by kernel_rfl

theorem path_forward : checked r#"var cursor=/m/g;var hits=0;cursor.exec=function(){hits+=1;if(hits===1){return {length:1,index:0,0:7};} else if(hits===2){return {length:1,index:3,0:7};}return null;};assert.sameValue(cursor[Symbol.replace]('pqrs','#'),'#qr#');assert.sameValue(hits,3);"# = some true := by kernel_rfl

theorem path_mixed : checked r#"var cursor=/m/g;var hits=0;cursor.exec=function(){hits+=1;if(hits===1){return {length:1,index:0,0:7};} else if(hits===2){return {length:1,index:0,0:7};} else if(hits===3){return {length:1,index:2,0:7};}return null;};assert.sameValue(cursor[Symbol.replace]('pqrs','#'),'#q#s');assert.sameValue(hits,4);"# = some true := by kernel_rfl

theorem path_after : checked r#"var cursor=/m/g;var hits=0;cursor.exec=function(){hits+=1;if(hits===1){return {length:1,index:9,0:7};} else if(hits===2){return {length:1,index:1,0:7};}return null;};assert.sameValue(cursor[Symbol.replace]('pqrs','#'),'pqrs#');assert.sameValue(hits,3);"# = some true := by kernel_rfl

end JsProof.Test262.RegExpSeries.Controls

#print axioms JsProof.Test262.RegExpSeries.Controls.path_overlap
#print axioms JsProof.Test262.RegExpSeries.Controls.path_forward
#print axioms JsProof.Test262.RegExpSeries.Controls.path_mixed
#print axioms JsProof.Test262.RegExpSeries.Controls.path_after
