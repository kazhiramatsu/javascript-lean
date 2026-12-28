import Test262RegExpKind
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpKind.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem objects_direct : checked r#"var r=/a?/i;assert.sameValue(typeof r,'object');assert.sameValue(r.constructor,RegExp);assert.sameValue(r instanceof RegExp,true);"# = some true := by kernel_rfl

theorem objects_negative : checked r#"var r=new RegExp;assert.sameValue(Function.prototype.isPrototypeOf(r),false);assert.sameValue(r instanceof Function,false);"# = some true := by kernel_rfl

theorem objects_function : checked r#"assert.sameValue(Function.prototype.isPrototypeOf(RegExp),true);assert.sameValue(typeof RegExp,'function');assert.sameValue(RegExp.constructor,Function);"# = some true := by kernel_rfl

theorem objects_both : checked r#"var r=RegExp('a|b','i');assert.sameValue(RegExp.prototype.isPrototypeOf(r),true);assert.sameValue(Object.prototype.isPrototypeOf(r),true);"# = some true := by kernel_rfl

end JsProof.Test262.RegExpKind.Controls

#print axioms JsProof.Test262.RegExpKind.Controls.objects_direct
#print axioms JsProof.Test262.RegExpKind.Controls.objects_negative
#print axioms JsProof.Test262.RegExpKind.Controls.objects_function
#print axioms JsProof.Test262.RegExpKind.Controls.objects_both
