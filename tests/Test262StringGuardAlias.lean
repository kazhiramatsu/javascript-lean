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

theorem alias_match : checked r#"var localMethod=String.prototype.match; assert.sameValue(typeof localMethod,'function','intrinsic'); assert.throws(TypeError,function() { localMethod.call(null,/./); },'receiver'); assert.throws(TypeError,function() { localMethod.call(undefined,/./); },'receiver');"# = some true := by kernel_rfl

theorem alias_matchAll : checked r#"var localMethod=String.prototype.matchAll; assert.sameValue(typeof localMethod,'function','intrinsic'); assert.throws(TypeError,function() { localMethod.call(undefined,/./); },'receiver');"# = some true := by kernel_rfl

theorem alias_replace : checked r#"var localMethod=String.prototype.replace; assert.sameValue(typeof localMethod,'function','intrinsic'); assert.throws(TypeError,function() { localMethod.call(null,'x','z'); },'receiver');"# = some true := by kernel_rfl

theorem alias_replaceAll : checked r#"var localMethod=String.prototype.replaceAll; assert.sameValue(typeof localMethod,'function','intrinsic'); assert.throws(TypeError,function() { localMethod.call(undefined,/./,'x'); },'receiver');"# = some true := by kernel_rfl

theorem alias_search : checked r#"var localMethod=String.prototype.search; assert.sameValue(typeof localMethod,'function','intrinsic'); assert.throws(TypeError,function() { localMethod.call(undefined,/./); },'receiver');"# = some true := by kernel_rfl

theorem alias_upper : checked r#"var localMethod=String.prototype.toUpperCase; assert.sameValue(typeof localMethod,'function','intrinsic'); assert.throws(TypeError,function() { localMethod.call(null); },'receiver');"# = some true := by kernel_rfl

theorem alias_lower : checked r#"var localMethod=String.prototype.toLowerCase; assert.sameValue(typeof localMethod,'function','intrinsic'); assert.throws(TypeError,function() { localMethod.call(null); },'receiver');"# = some true := by kernel_rfl

theorem alias_later : checked r#"var localMethod=String.prototype.toLowerCase; assert.sameValue(typeof localMethod,'function','intrinsic'); assert.throws(TypeError,function() { localMethod.call(null); },'receiver'); assert.throws(TypeError,function() { localMethod.call(7); },'receiver');"# = some false := by kernel_rfl

theorem alias_regexp : checked r#"var localMethod=String.prototype.search; assert.sameValue(typeof localMethod,'function','intrinsic'); assert.throws(TypeError,function() { localMethod.call(/./); },'receiver');"# = some false := by kernel_rfl

theorem alias_zero : checked r#"var localMethod=String.prototype.split; assert.sameValue(typeof localMethod,'function','intrinsic'); assert.throws(TypeError,function() { localMethod.call(0,'x'); },'receiver');"# = some false := by kernel_rfl

end JsProof.Test262.StringGuard.Controls

#print axioms JsProof.Test262.StringGuard.Controls.alias_match
#print axioms JsProof.Test262.StringGuard.Controls.alias_matchAll
#print axioms JsProof.Test262.StringGuard.Controls.alias_replace
#print axioms JsProof.Test262.StringGuard.Controls.alias_replaceAll
#print axioms JsProof.Test262.StringGuard.Controls.alias_search
#print axioms JsProof.Test262.StringGuard.Controls.alias_upper
#print axioms JsProof.Test262.StringGuard.Controls.alias_lower
#print axioms JsProof.Test262.StringGuard.Controls.alias_later
#print axioms JsProof.Test262.StringGuard.Controls.alias_regexp
#print axioms JsProof.Test262.StringGuard.Controls.alias_zero
