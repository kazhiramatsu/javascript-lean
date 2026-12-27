import Test262Forward
import Test262Reflexivity

/-! Parsed programs outside the closed evaluation domain. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForwardScripts.Unsupported

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem missing_capture : checked r#"var send=function(){missing=arguments;return Array.prototype.indexOf.call(arguments,2);};assert.sameValue(send(2),0);"# = some false := by kernel_rfl

theorem missing_free : checked r#"var send=function(){return Array.prototype.indexOf.call(arguments,clue);};assert.sameValue(send(2),0);"# = some false := by kernel_rfl

theorem missing_closure : checked r#"var send=function(){return Array.prototype.every.call(arguments,callbackfn);};assert(send(4));"# = some false := by kernel_rfl

theorem absent_read : checked r#"function cb(){return unknown;}var send=function(){return Array.prototype.every.call(arguments,cb);};assert(send(4));"# = some false := by kernel_rfl

theorem missing_declaration_assignment : checked r#"function cb(){saved=7;return true;}var send=function(){return Array.prototype.every.call(arguments,cb);};assert(send(4));"# = some false := by kernel_rfl

theorem ignored_failure : checked r#"function cb(){return true;}var send=function(){return Array.prototype.every.call(arguments,cb);};assert(send(4));outerUnknown=7;"# = some false := by kernel_rfl

theorem no_assertion : checked r#"var send=function(){return Array.prototype.indexOf.call(arguments,2);};send(2);"# = some false := by kernel_rfl

theorem earlier_only : checked r#"assert(true);var send=function(){return Array.prototype.indexOf.call(arguments,2);};send(2);"# = some false := by kernel_rfl

theorem stale_write : checked r#"var target=2;function cb(target){target=3;return true;}var send=function(){return Array.prototype.every.call(arguments,cb);};assert(send(4));"# = some false := by kernel_rfl

theorem stale_increment : checked r#"var target=2;function cb(target){target++;return true;}var send=function(){return Array.prototype.every.call(arguments,cb);};assert(send(4));"# = some false := by kernel_rfl

theorem callback_collision : checked r#"function cb(){return true;}function cb(){return false;}var send=function(){return Array.prototype.every.call(arguments,cb);};assert(send(4));"# = some false := by kernel_rfl

end JsProof.Test262.ForwardScripts.Unsupported

#print axioms JsProof.Test262.ForwardScripts.Unsupported.missing_capture
#print axioms JsProof.Test262.ForwardScripts.Unsupported.missing_free
#print axioms JsProof.Test262.ForwardScripts.Unsupported.missing_closure
#print axioms JsProof.Test262.ForwardScripts.Unsupported.absent_read
#print axioms JsProof.Test262.ForwardScripts.Unsupported.missing_declaration_assignment
#print axioms JsProof.Test262.ForwardScripts.Unsupported.ignored_failure
#print axioms JsProof.Test262.ForwardScripts.Unsupported.no_assertion
#print axioms JsProof.Test262.ForwardScripts.Unsupported.earlier_only
#print axioms JsProof.Test262.ForwardScripts.Unsupported.stale_write
#print axioms JsProof.Test262.ForwardScripts.Unsupported.stale_increment
#print axioms JsProof.Test262.ForwardScripts.Unsupported.callback_collision
