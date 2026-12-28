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

theorem bad_call : checked r#"var data={};var seen;data[Symbol.toPrimitive]=function(pref){seen=pref;};var rx=/t/;rx.exec=function(){return {length:1,index:data,0:'p'};};assert.sameValue(rx[Symbol.replace]('pqr','$`'),'qr');assert.sameValue(seen,'string');"# = some false := by kernel_rfl

theorem bad_default : checked r#"var data={};var seen;data[Symbol.toPrimitive]=function(pref){seen=pref;};var rx=/t/;rx.exec=function(){return {length:1,index:data,0:'p'};};assert.sameValue(rx[Symbol.replace]('pqr','$`'),'qr');assert.sameValue(seen,'default');"# = some false := by kernel_rfl

theorem bad_text : checked r#"var data={};var seen;data[Symbol.toPrimitive]=function(pref){seen=pref;};var rx=/t/;rx.exec=function(){return {length:1,index:data,0:'p'};};assert.sameValue(rx[Symbol.replace]('pqr','$`'),'pqr');assert.sameValue(seen,'number');"# = some false := by kernel_rfl

theorem bad_missing : checked r#"var data={};var seen;data[Symbol.toPrimitive]=function(pref){seen=pref;};var rx=/t/;rx.exec=function(){return {index:0,0:data};};assert.sameValue(rx[Symbol.replace]('pqr','$&'),'undefined');assert.sameValue(seen,undefined);"# = some false := by kernel_rfl

end JsProof.Test262.RegExpHint.Controls

#print axioms JsProof.Test262.RegExpHint.Controls.bad_call
#print axioms JsProof.Test262.RegExpHint.Controls.bad_default
#print axioms JsProof.Test262.RegExpHint.Controls.bad_text
#print axioms JsProof.Test262.RegExpHint.Controls.bad_missing
