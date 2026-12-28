import Test262RegExpHint
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpHint.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_symbol : accepted "var data={};var seen;data[Symbol.toStringTag]=function(pref){seen=pref;};var rx=/t/;rx.exec=function(){return {length:1,index:data,0:'p'};};assert.sameValue(rx[Symbol.replace]('pqr','$`'),'qr');assert.sameValue(seen,'number');" = false := by kernel_rfl

theorem excluded_shadow : accepted "var data={};var seen;data[Symbol.toPrimitive]=function(seen){seen=seen;};var rx=/t/;rx.exec=function(){return {length:1,index:data,0:'p'};};assert.sameValue(rx[Symbol.replace]('pqr','$`'),'qr');assert.sameValue(seen,'number');" = false := by kernel_rfl

theorem excluded_receiver : accepted "var data={};var seen;other[Symbol.toPrimitive]=function(pref){seen=pref;};var rx=/t/;rx.exec=function(){return {length:1,index:data,0:'p'};};assert.sameValue(rx[Symbol.replace]('pqr','$`'),'qr');assert.sameValue(seen,'number');" = false := by kernel_rfl

theorem excluded_extra : accepted "var data={};var seen;data[Symbol.toPrimitive]=function(pref){seen=pref;return 1;};var rx=/t/;rx.exec=function(){return {length:1,index:data,0:'p'};};assert.sameValue(rx[Symbol.replace]('pqr','$`'),'qr');assert.sameValue(seen,'number');" = false := by kernel_rfl

theorem excluded_index : accepted "var data={};var seen;data[Symbol.toPrimitive]=function(pref){seen=pref;};var rx=/t/;rx.exec=function(){return {length:1,index:unknown,0:'p'};};assert.sameValue(rx[Symbol.replace]('pqr','$`'),'qr');assert.sameValue(seen,'number');" = false := by kernel_rfl

theorem excluded_groups : accepted "var data={};var seen;data[Symbol.toPrimitive]=function(pref){seen=pref;};var rx=/t/;rx.exec=function(){return {length:1,groups:data,0:'p'};};assert.sameValue(rx[Symbol.replace]('pqr','$`'),'qr');assert.sameValue(seen,'number');" = false := by kernel_rfl

theorem excluded_observation : accepted "var data={};var seen;data[Symbol.toPrimitive]=function(pref){seen=pref;};var rx=/t/;rx.exec=function(){return {length:1,index:data,0:'p'};};assert.sameValue(rx[Symbol.replace]('pqr','$`'),'qr');assert.sameValue(data,'number');" = false := by kernel_rfl

theorem excluded_end : accepted "var data={};var seen;data[Symbol.toPrimitive]=function(pref){seen=pref;};var rx=/t/;rx.exec=function(){return {length:1,index:data,0:'p'};};assert.sameValue(rx[Symbol.replace]('pqr','$`'),'qr');assert.sameValue(seen,'number');data=null;" = false := by kernel_rfl

end JsProof.Test262.RegExpHint.Boundary

#print axioms JsProof.Test262.RegExpHint.Boundary.excluded_symbol
#print axioms JsProof.Test262.RegExpHint.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpHint.Boundary.excluded_receiver
#print axioms JsProof.Test262.RegExpHint.Boundary.excluded_extra
#print axioms JsProof.Test262.RegExpHint.Boundary.excluded_index
#print axioms JsProof.Test262.RegExpHint.Boundary.excluded_groups
#print axioms JsProof.Test262.RegExpHint.Boundary.excluded_observation
#print axioms JsProof.Test262.RegExpHint.Boundary.excluded_end
