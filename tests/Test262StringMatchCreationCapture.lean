import Test262StringMatchCreation
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringMatchCreation.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem capture_undefined : checked r#"var spare=/a/d;var n=0;var last;var spareObj={};var key='w';var src={[Symbol.toPrimitive]:function(){n++;return key;}};RegExp.prototype[Symbol.matchAll]=function(token){last=token;};String.prototype.matchAll.call(src,undefined);assert.sameValue(n,1);assert.sameValue(last,key);"# = some true := by kernel_rfl

theorem capture_twice : checked r#"var spare=/a/d;var n=0;var last;var spareObj={};var key='w';var src={[Symbol.toPrimitive]:function(){n++;return key;}};RegExp.prototype[Symbol.matchAll]=function(token){last=token;};String.prototype.matchAll.call(src,null);assert.sameValue(n,1);assert.sameValue(last,key);String.prototype.matchAll.call(src,undefined);assert.sameValue(n,2);assert.sameValue(last,key);"# = some true := by kernel_rfl

theorem capture_zero : checked r#"var spare=/a/d;var n=0;var last;var spareObj={};var key='w';var src={[Symbol.toPrimitive]:function(){n++;return key;}};RegExp.prototype[Symbol.matchAll]=function(token){last=token;};String.prototype.matchAll.call(src,undefined);assert.sameValue(n,0);assert.sameValue(last,key);"# = some false := by kernel_rfl

theorem capture_extra : checked r#"var spare=/a/d;var n=0;var last;var spareObj={};var key='w';var src={[Symbol.toPrimitive]:function(){n++;return key;}};RegExp.prototype[Symbol.matchAll]=function(token){last=token;};String.prototype.matchAll.call(src,null);assert.sameValue(n,1);assert.sameValue(last,key);String.prototype.matchAll.call(src,null);assert.sameValue(n,3);assert.sameValue(last,key);"# = some false := by kernel_rfl

end JsProof.Test262.StringMatchCreation.Controls

#print axioms JsProof.Test262.StringMatchCreation.Controls.capture_undefined
#print axioms JsProof.Test262.StringMatchCreation.Controls.capture_twice
#print axioms JsProof.Test262.StringMatchCreation.Controls.capture_zero
#print axioms JsProof.Test262.StringMatchCreation.Controls.capture_extra
