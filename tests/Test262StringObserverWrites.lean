import Test262StringObserver
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringObserver.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem writes_repeat : checked r#"var journal='^';function wrap(lbl,a,b){return {toString:function(){journal += '#T' + lbl;return a;},valueOf:function(){journal += '#V' + lbl;return b;}};};var r=wrap('x',{},'R');var n=wrap('n',2,{});var f=wrap('f',{},'ab');var ans=String.prototype.repeat.call(r,n);assert.sameValue(ans,'RR');assert.sameValue(journal,'^#'+['Tx','Vx','Vn','Tn'].join('#'),journal);"# = some true := by kernel_rfl

theorem writes_empty : checked r#"var journal='^';function wrap(lbl,a,b){return {toString:function(){journal += '#T' + lbl;return a;},valueOf:function(){journal += '#V' + lbl;return b;}};};var r=wrap('x',{},'R');var n=wrap('n',5,{});var f=wrap('f','','q');var ans=String.prototype.padStart.call(r,n,f);assert.sameValue(ans,'R');assert.sameValue(journal,'^#'+['Tx','Vx','Vn','Tn','Tf'].join('#'),journal);"# = some true := by kernel_rfl

theorem writes_swapped : checked r#"var journal='^';function wrap(lbl,a,b){return {toString:function(){journal += '#T' + lbl;return a;},valueOf:function(){journal += '#V' + lbl;return b;}};};var r=wrap('x',{},'R');var n=wrap('n',5,{});var f=wrap('f',{},'ab');var ans=String.prototype.padEnd.call(r,n,f);assert.sameValue(ans,'Rabab');assert.sameValue(journal,'^#'+['Tx','Vx','Tn','Vn','Tf','Vf'].join('#'),journal);"# = some false := by kernel_rfl

theorem writes_unneeded : checked r#"var journal='^';function wrap(lbl,a,b){return {toString:function(){journal += '#T' + lbl;return a;},valueOf:function(){journal += '#V' + lbl;return b;}};};var r=wrap('x',{},'R');var n=wrap('n',{},0);var f=wrap('f',{},'ab');var ans=String.prototype.padEnd.call(r,n,f);assert.sameValue(ans,'R');assert.sameValue(journal,'^#'+['Tx','Vx','Vn','Tf'].join('#'),journal);"# = some false := by kernel_rfl

theorem writes_result : checked r#"var journal='^';function wrap(lbl,a,b){return {toString:function(){journal += '#T' + lbl;return a;},valueOf:function(){journal += '#V' + lbl;return b;}};};var r=wrap('x',{},'R');var n=wrap('n',5,{});var f=wrap('f',{},'ab');var ans=String.prototype.padStart.call(r,n,f);assert.sameValue(ans,'Rabab');assert.sameValue(journal,'^#'+['Tx','Vx','Vn','Tn','Tf','Vf'].join('#'),journal);"# = some false := by kernel_rfl

end JsProof.Test262.StringObserver.Controls

#print axioms JsProof.Test262.StringObserver.Controls.writes_repeat
#print axioms JsProof.Test262.StringObserver.Controls.writes_empty
#print axioms JsProof.Test262.StringObserver.Controls.writes_swapped
#print axioms JsProof.Test262.StringObserver.Controls.writes_unneeded
#print axioms JsProof.Test262.StringObserver.Controls.writes_result
