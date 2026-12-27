import Test262StringObserver
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringObserver.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem mask_log : accepted "var journal='^';function wrap(journal,a,b){return {toString:function(){journal += '#T' + journal;return a;},valueOf:function(){journal += '#V' + journal;return b;}};};var r=wrap('x',{},'R');var n=wrap('n',5,{});var f=wrap('f',{},'ab');var ans=String.prototype.padEnd.call(r,n,f);assert.sameValue(ans,'Rabab');assert.sameValue(journal,'^#'+['Tx','Vx','Vn','Tn','Tf','Vf'].join('#'),journal);" = false := by kernel_rfl

theorem bad_parameter : accepted "var journal='^';function wrap(lbl,a,b){return {toString:function(){journal += '#T' + lbl;return unbound;},valueOf:function(){journal += '#V' + lbl;return b;}};};var r=wrap('x',{},'R');var n=wrap('n',5,{});var f=wrap('f',{},'ab');var ans=String.prototype.padEnd.call(r,n,f);assert.sameValue(ans,'Rabab');assert.sameValue(journal,'^#'+['Tx','Vx','Vn','Tn','Tf','Vf'].join('#'),journal);" = false := by kernel_rfl

theorem missing_receiver : accepted "var journal='^';function wrap(lbl,a,b){return {toString:function(){journal += '#T' + lbl;return a;},valueOf:function(){journal += '#V' + lbl;return b;}};};var r=wrap('x',{},'R');var n=wrap('n',5,{});var f=wrap('f',{},'ab');var ans=String.prototype.padEnd.call(elsewhere,n,f);assert.sameValue(ans,'Rabab');assert.sameValue(journal,'^#'+['Tx','Vx','Vn','Tn','Tf','Vf'].join('#'),journal);" = false := by kernel_rfl

theorem split_assignment : accepted "var journal='^';function wrap(lbl,a,b){return {toString:function(){journal + = '#T' + lbl;return a;},valueOf:function(){journal += '#V' + lbl;return b;}};};var r=wrap('x',{},'R');var n=wrap('n',5,{});var f=wrap('f',{},'ab');var ans=String.prototype.padEnd.call(r,n,f);assert.sameValue(ans,'Rabab');assert.sameValue(journal,'^#'+['Tx','Vx','Vn','Tn','Tf','Vf'].join('#'),journal);" = false := by kernel_rfl

theorem newline_return : accepted "var journal='^';function wrap(lbl,a,b){return {toString:function(){journal += '#T' + lbl;return\na;},valueOf:function(){journal += '#V' + lbl;return b;}};};var r=wrap('x',{},'R');var n=wrap('n',5,{});var f=wrap('f',{},'ab');var ans=String.prototype.padEnd.call(r,n,f);assert.sameValue(ans,'Rabab');assert.sameValue(journal,'^#'+['Tx','Vx','Vn','Tn','Tf','Vf'].join('#'),journal);" = false := by kernel_rfl

theorem shadow_assert : accepted "var journal='^';function wrap(lbl,a,b){return {toString:function(){journal += '#T' + lbl;return a;},valueOf:function(){journal += '#V' + lbl;return b;}};};var r=wrap('x',{},'R');var n=wrap('n',5,{});var f=wrap('f',{},'ab');var assert=String.prototype.padEnd.call(r,n,f);assert.sameValue(assert,'Rabab');assert.sameValue(journal,'^#'+['Tx','Vx','Vn','Tn','Tf','Vf'].join('#'),journal);" = false := by kernel_rfl

theorem trailing : accepted "var journal='^';function wrap(lbl,a,b){return {toString:function(){journal += '#T' + lbl;return a;},valueOf:function(){journal += '#V' + lbl;return b;}};};var r=wrap('x',{},'R');var n=wrap('n',5,{});var f=wrap('f',{},'ab');var ans=String.prototype.padEnd.call(r,n,f);assert.sameValue(ans,'Rabab');assert.sameValue(journal,'^#'+['Tx','Vx','Vn','Tn','Tf','Vf'].join('#'),journal);unparsed();" = false := by kernel_rfl

end JsProof.Test262.StringObserver.Boundary

#print axioms JsProof.Test262.StringObserver.Boundary.mask_log
#print axioms JsProof.Test262.StringObserver.Boundary.bad_parameter
#print axioms JsProof.Test262.StringObserver.Boundary.missing_receiver
#print axioms JsProof.Test262.StringObserver.Boundary.split_assignment
#print axioms JsProof.Test262.StringObserver.Boundary.newline_return
#print axioms JsProof.Test262.StringObserver.Boundary.shadow_assert
#print axioms JsProof.Test262.StringObserver.Boundary.trailing
