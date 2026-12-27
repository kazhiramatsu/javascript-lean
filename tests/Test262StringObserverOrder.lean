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

theorem order_left : checked r#"var journal='^';function wrap(lbl,a,b){return {toString:function(){journal += '#T' + lbl;return a;},valueOf:function(){journal += '#V' + lbl;return b;}};};var r=wrap('x',{},'R');var n=wrap('n',5,{});var f=wrap('f',{},'ab');var ans=String.prototype.padStart.call(r,n,f);assert.sameValue(ans,'ababR');assert.sameValue(journal,'^#'+['Tx','Vx','Vn','Tn','Tf','Vf'].join('#'),journal);"# = some true := by kernel_rfl

theorem order_right : checked r#"var journal='^';function wrap(lbl,a,b){return {toString:function(){journal += '#T' + lbl;return a;},valueOf:function(){journal += '#V' + lbl;return b;}};};var r=wrap('x',{},'R');var n=wrap('n',5,{});var f=wrap('f',{},'ab');var ans=String.prototype.padEnd.call(r,n,f);assert.sameValue(ans,'Rabab');assert.sameValue(journal,'^#'+['Tx','Vx','Vn','Tn','Tf','Vf'].join('#'),journal);"# = some true := by kernel_rfl

theorem order_skip : checked r#"var journal='^';function wrap(lbl,a,b){return {toString:function(){journal += '#T' + lbl;return a;},valueOf:function(){journal += '#V' + lbl;return b;}};};var r=wrap('x',{},'R');var n=wrap('n',{},0);var f=wrap('f',{},'ab');var ans=String.prototype.padEnd.call(r,n,f);assert.sameValue(ans,'R');assert.sameValue(journal,'^#'+['Tx','Vx','Vn'].join('#'),journal);"# = some true := by kernel_rfl

theorem order_repeated : checked r#"var journal='^';function wrap(lbl,a,b){return {toString:function(){journal += '#T' + lbl;return a;},valueOf:function(){journal += '#V' + lbl;return b;}};};var r=wrap('x',{},'R');var n=wrap('n',5,{});var f=wrap('f',{},'ab');var ans=String.prototype.concat.call(r,f,f);assert.sameValue(ans,'Rabab');assert.sameValue(journal,'^#'+['Tx','Vx','Tf','Vf','Tf','Vf'].join('#'),journal);"# = some true := by kernel_rfl

end JsProof.Test262.StringObserver.Controls

#print axioms JsProof.Test262.StringObserver.Controls.order_left
#print axioms JsProof.Test262.StringObserver.Controls.order_right
#print axioms JsProof.Test262.StringObserver.Controls.order_skip
#print axioms JsProof.Test262.StringObserver.Controls.order_repeated
