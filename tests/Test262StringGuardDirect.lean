import Test262StringGuard
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringGuard.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem direct_iterator : checked r#"assert.sameValue(typeof String.prototype[Symbol.iterator],'function','intrinsic'); assert.throws(TypeError,function() { String.prototype[Symbol.iterator].call(null); },'receiver'); assert.throws(TypeError,function() { String.prototype[Symbol.iterator].call(undefined); },'receiver');"# = some true := by kernel_rfl

theorem direct_no_receiver : checked r#"assert.sameValue(typeof String.prototype.normalize,'function','intrinsic'); assert.throws(TypeError,function() { String.prototype.normalize.call(); },'receiver');"# = some true := by kernel_rfl

theorem direct_form : checked r#"assert.sameValue(typeof String.prototype.normalize,'function','intrinsic'); assert.throws(TypeError,function() { String.prototype.normalize.call(null,'invalid'); },'receiver');"# = some true := by kernel_rfl

theorem direct_split : checked r#"assert.sameValue(typeof String.prototype.split,'function','intrinsic'); assert.throws(TypeError,function() { String.prototype.split.call(undefined,/./,7); },'receiver');"# = some true := by kernel_rfl

theorem direct_locale : checked r#"assert.sameValue(typeof String.prototype.toLocaleUpperCase,'function','intrinsic'); assert.throws(TypeError,function() { String.prototype.toLocaleUpperCase.call(null,0); },'receiver'); assert.throws(TypeError,function() { String.prototype.toLocaleUpperCase.call(undefined); },'receiver');"# = some true := by kernel_rfl

theorem direct_compare : checked r#"assert.sameValue(typeof String.prototype.localeCompare,'function','intrinsic'); assert.throws(TypeError,function() { String.prototype.localeCompare.call(undefined,'x'); },'receiver');"# = some true := by kernel_rfl

theorem direct_empty : checked r#"assert.sameValue(typeof String.prototype.normalize,'function','intrinsic'); assert.throws(TypeError,function() { String.prototype.normalize.call(''); },'receiver');"# = some false := by kernel_rfl

theorem direct_boolean : checked r#"assert.sameValue(typeof String.prototype.toLocaleLowerCase,'function','intrinsic'); assert.throws(TypeError,function() { String.prototype.toLocaleLowerCase.call(false); },'receiver');"# = some false := by kernel_rfl

theorem direct_text : checked r#"assert.sameValue(typeof String.prototype[Symbol.iterator],'function','intrinsic'); assert.throws(TypeError,function() { String.prototype[Symbol.iterator].call('abc'); },'receiver');"# = some false := by kernel_rfl

end JsProof.Test262.StringGuard.Controls

#print axioms JsProof.Test262.StringGuard.Controls.direct_iterator
#print axioms JsProof.Test262.StringGuard.Controls.direct_no_receiver
#print axioms JsProof.Test262.StringGuard.Controls.direct_form
#print axioms JsProof.Test262.StringGuard.Controls.direct_split
#print axioms JsProof.Test262.StringGuard.Controls.direct_locale
#print axioms JsProof.Test262.StringGuard.Controls.direct_compare
#print axioms JsProof.Test262.StringGuard.Controls.direct_empty
#print axioms JsProof.Test262.StringGuard.Controls.direct_boolean
#print axioms JsProof.Test262.StringGuard.Controls.direct_text
