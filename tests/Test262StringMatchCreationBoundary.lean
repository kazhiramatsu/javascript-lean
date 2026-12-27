import Test262StringMatchCreation
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringMatchCreation.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem wrong_return : accepted "var n=0;var keep={};RegExp.prototype[Symbol.matchAll]=function(){n++;return n;};assert.sameValue('k'.matchAll(),keep);assert.sameValue(n,1);" = false := by kernel_rfl

theorem wrong_receiver : accepted "var spare=/a/d;var n=0;var last;var spareObj={};var key='w';var src={[Symbol.toPrimitive]:function(){n++;return key;}};RegExp.prototype[Symbol.matchAll]=function(token){last=token;};String.prototype.matchAll.call(last,null);assert.sameValue(n,1);assert.sameValue(last,key);" = false := by kernel_rfl

theorem wrong_capture : accepted "var spare=/a/d;var n=0;var last;var spareObj={};var key='w';var src={[Symbol.toPrimitive]:function(){n++;return key;}};RegExp.prototype[Symbol.matchAll]=function(token){last=key;};String.prototype.matchAll.call(src,null);assert.sameValue(n,1);assert.sameValue(last,key);" = false := by kernel_rfl

theorem uses_match : accepted "var n=0;var keep={};RegExp.prototype[Symbol.match]=function(){n++;return keep;};assert.sameValue('k'.matchAll(),keep);assert.sameValue(n,1);" = false := by kernel_rfl

theorem non_null : accepted "var n=0;var keep={};RegExp.prototype[Symbol.matchAll]=function(){n++;return keep;};assert.sameValue('k'.matchAll('ok'),keep);assert.sameValue(n,1);" = false := by kernel_rfl

theorem no_assertions : accepted "var n=0;var keep={};RegExp.prototype[Symbol.matchAll]=function(){n++;return keep;};" = false := by kernel_rfl

theorem captured_intrinsic : accepted "var spare=/a/d;var n=0;var last;var spareObj={};var RegExp='w';var src={[Symbol.toPrimitive]:function(){n++;return RegExp;}};RegExp.prototype[Symbol.matchAll]=function(token){last=token;};String.prototype.matchAll.call(src,null);assert.sameValue(n,1);assert.sameValue(last,RegExp);" = false := by kernel_rfl

theorem shadow : accepted "var spare=/a/d;var n=0;var last;var spareObj={};var key='w';var src={[Symbol.toPrimitive]:function(){n++;return key;}};RegExp.prototype[Symbol.matchAll]=function(last){last=last;};String.prototype.matchAll.call(src,undefined);assert.sameValue(n,1);assert.sameValue(last,key);" = false := by kernel_rfl

theorem return_line : accepted "var spare=/a/d;var n=0;var last;var spareObj={};var key='w';var src={[Symbol.toPrimitive]:function(){n++;return\nkey;}};RegExp.prototype[Symbol.matchAll]=function(token){last=token;};String.prototype.matchAll.call(src,null);assert.sameValue(n,1);assert.sameValue(last,key);" = false := by kernel_rfl

theorem alternate : accepted "var spare=/a/d;var n=0;var last;var spareObj={};var key='w';var src={[Symbol.toString]:function(){n++;return key;}};RegExp.prototype[Symbol.matchAll]=function(token){last=token;};String.prototype.matchAll.call(src,null);assert.sameValue(n,1);assert.sameValue(last,key);" = false := by kernel_rfl

theorem incomplete : accepted "var spare=/a/d;var n=0;var last;var spareObj={};var key='w';var src={[Symbol.toPrimitive]:function(){n++;return key;}};RegExp.prototype[Symbol.matchAll]=function(token){last=token;};String.prototype.matchAll.call(src,null);assert.sameValue(n,1);" = false := by kernel_rfl

theorem extra : accepted "var n=0;var keep={};RegExp.prototype[Symbol.matchAll]=function(){n++;return keep;};assert.sameValue('k'.matchAll(),keep);assert.sameValue(n,1);stop();" = false := by kernel_rfl

end JsProof.Test262.StringMatchCreation.Boundary

#print axioms JsProof.Test262.StringMatchCreation.Boundary.wrong_return
#print axioms JsProof.Test262.StringMatchCreation.Boundary.wrong_receiver
#print axioms JsProof.Test262.StringMatchCreation.Boundary.wrong_capture
#print axioms JsProof.Test262.StringMatchCreation.Boundary.uses_match
#print axioms JsProof.Test262.StringMatchCreation.Boundary.non_null
#print axioms JsProof.Test262.StringMatchCreation.Boundary.no_assertions
#print axioms JsProof.Test262.StringMatchCreation.Boundary.captured_intrinsic
#print axioms JsProof.Test262.StringMatchCreation.Boundary.shadow
#print axioms JsProof.Test262.StringMatchCreation.Boundary.return_line
#print axioms JsProof.Test262.StringMatchCreation.Boundary.alternate
#print axioms JsProof.Test262.StringMatchCreation.Boundary.incomplete
#print axioms JsProof.Test262.StringMatchCreation.Boundary.extra
