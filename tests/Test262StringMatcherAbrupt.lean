import Test262StringMatcher
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringMatcher.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem abrupt_read : checked r#"Object.defineProperty(RegExp.prototype,Symbol.matchAll,{get(){throw new Test262Error();}});assert.throws(Test262Error,function(){'t'.matchAll(/z/gi);});"# = some true := by kernel_rfl

theorem abrupt_invoke : checked r#"RegExp.prototype[Symbol.matchAll]=function(){throw new Test262Error();};assert.throws(Test262Error,function(){'t'.matchAll(/z/gi);});"# = some true := by kernel_rfl

theorem abrupt_non_global : checked r#"Object.defineProperty(RegExp.prototype,Symbol.matchAll,{get(){throw new Test262Error();}});assert.throws(Test262Error,function(){'t'.matchAll(/z/i);});"# = some false := by kernel_rfl

theorem abrupt_preflight : checked r#"RegExp.prototype[Symbol.matchAll]=function(){throw new Test262Error();};assert.throws(TypeError,function(){'t'.matchAll(/z/i);});"# = some true := by kernel_rfl

theorem abrupt_class : checked r#"RegExp.prototype[Symbol.matchAll]=function(){throw new Test262Error();};assert.throws(TypeError,function(){'t'.matchAll(/z/gi);});"# = some false := by kernel_rfl

theorem abrupt_replace : checked r#"Object.defineProperty(RegExp.prototype,Symbol.replace,{get(){throw new Test262Error();}});assert.throws(Test262Error,function(){'t'.replaceAll(/z/gi);});"# = some true := by kernel_rfl

end JsProof.Test262.StringMatcher.Controls

#print axioms JsProof.Test262.StringMatcher.Controls.abrupt_read
#print axioms JsProof.Test262.StringMatcher.Controls.abrupt_invoke
#print axioms JsProof.Test262.StringMatcher.Controls.abrupt_non_global
#print axioms JsProof.Test262.StringMatcher.Controls.abrupt_preflight
#print axioms JsProof.Test262.StringMatcher.Controls.abrupt_class
#print axioms JsProof.Test262.StringMatcher.Controls.abrupt_replace
