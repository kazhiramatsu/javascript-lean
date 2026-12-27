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

theorem returns_null : checked r#"var n=0;var keep={};RegExp.prototype[Symbol.matchAll]=function(){n++;return keep;};assert.sameValue('k'.matchAll(null),keep);assert.sameValue(n,1);"# = some true := by kernel_rfl

theorem returns_missing : checked r#"var n=0;var keep={};RegExp.prototype[Symbol.matchAll]=function(){n++;return keep;};assert.sameValue('k'.matchAll(),keep);assert.sameValue(n,1);"# = some true := by kernel_rfl

theorem returns_twice : checked r#"var n=0;var keep={};RegExp.prototype[Symbol.matchAll]=function(){n++;return keep;};assert.sameValue('k'.matchAll(undefined),keep);assert.sameValue(n,1);assert.sameValue('k'.matchAll(null),keep);assert.sameValue(n,2);"# = some true := by kernel_rfl

theorem returns_skip : checked r#"var n=0;var keep={};RegExp.prototype[Symbol.matchAll]=function(){n++;return keep;};assert.sameValue('k'.matchAll(null),keep);assert.sameValue(n,0);"# = some false := by kernel_rfl

theorem returns_stale : checked r#"var n=0;var keep={};RegExp.prototype[Symbol.matchAll]=function(){n++;return keep;};assert.sameValue('k'.matchAll(undefined),keep);assert.sameValue(n,1);assert.sameValue('k'.matchAll(),keep);assert.sameValue(n,1);"# = some false := by kernel_rfl

end JsProof.Test262.StringMatchCreation.Controls

#print axioms JsProof.Test262.StringMatchCreation.Controls.returns_null
#print axioms JsProof.Test262.StringMatchCreation.Controls.returns_missing
#print axioms JsProof.Test262.StringMatchCreation.Controls.returns_twice
#print axioms JsProof.Test262.StringMatchCreation.Controls.returns_skip
#print axioms JsProof.Test262.StringMatchCreation.Controls.returns_stale
