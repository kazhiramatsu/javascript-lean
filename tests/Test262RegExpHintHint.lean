import Test262RegExpHint
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpHint.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem hint_number : checked r#"var data={};var seen;data[Symbol.toPrimitive]=function(pref){seen=pref;};var rx=/t/;rx.exec=function(){return {length:1,index:data,0:'p'};};assert.sameValue(rx[Symbol.replace]('pqr','$`'),'qr');assert.sameValue(seen,'number');"# = some true := by kernel_rfl

theorem hint_length : checked r#"var data={};var seen;data[Symbol.toPrimitive]=function(pref){seen=pref;};var rx=/t/;rx.exec=function(){return {length:data,index:1,0:'q'};};assert.sameValue(rx[Symbol.replace]('pqr','-'),'p-r');assert.sameValue(seen,'number');"# = some true := by kernel_rfl

theorem hint_match : checked r#"var data={};var seen;data[Symbol.toPrimitive]=function(pref){seen=pref;};var rx=/t/;rx.exec=function(){return {index:0,0:data};};assert.sameValue(rx[Symbol.replace]('pqr','$&'),'undefined');assert.sameValue(seen,'string');"# = some true := by kernel_rfl

theorem hint_capture : checked r#"var data={};var seen;data[Symbol.toPrimitive]=function(pref){seen=pref;};var rx=/t/;rx.exec=function(){return {index:1,0:'q',length:2,1:data};};assert.sameValue(rx[Symbol.replace]('pqr','$1'),'pundefinedr');assert.sameValue(seen,'string');"# = some true := by kernel_rfl

theorem hint_unread : checked r#"var data={};var seen;data[Symbol.toPrimitive]=function(pref){seen=pref;};var rx=/t/;rx.exec=function(){return {length:1,index:1,0:'q',1:data};};assert.sameValue(rx[Symbol.replace]('pqr','$1'),'p$1r');assert.sameValue(seen,undefined);"# = some true := by kernel_rfl

end JsProof.Test262.RegExpHint.Controls

#print axioms JsProof.Test262.RegExpHint.Controls.hint_number
#print axioms JsProof.Test262.RegExpHint.Controls.hint_length
#print axioms JsProof.Test262.RegExpHint.Controls.hint_match
#print axioms JsProof.Test262.RegExpHint.Controls.hint_capture
#print axioms JsProof.Test262.RegExpHint.Controls.hint_unread
