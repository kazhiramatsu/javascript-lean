import Test262StringFlags
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringFlags.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem hook_read : checked r#"let obj=/Q/ig;Object.defineProperty(obj,Symbol.matchAll,{get(){throw new Test262Error();}});assert.throws(Test262Error,function(){'x'. matchAll(obj);});"# = some true := by kernel_rfl

theorem hook_method : checked r#"var rx=/2/gm;rx[Symbol.matchAll]=function(){throw new Test262Error();};assert.throws(Test262Error,function(){'x'. matchAll(rx);});"# = some true := by kernel_rfl

theorem hook_borrowed : checked r#"var rx=/X/sg;rx[Symbol.replace]=function(){throw new Test262Error();};assert.throws(Test262Error,function(){'x'. replaceAll(rx);});"# = some true := by kernel_rfl

theorem hook_intercept : checked r#"let obj=/Q/i;Object.defineProperty(obj,Symbol.matchAll,{get(){throw new Test262Error();}});assert.throws(TypeError,function(){'x'. matchAll(obj);});"# = some true := by kernel_rfl

theorem hook_unreached : checked r#"let obj=/Q/i;Object.defineProperty(obj,Symbol.matchAll,{get(){throw new Test262Error();}});assert.throws(Test262Error,function(){'x'. matchAll(obj);});"# = some false := by kernel_rfl

theorem hook_class : checked r#"var rx=/2/gm;rx[Symbol.matchAll]=function(){throw new Test262Error();};assert.throws(TypeError,function(){'x'. matchAll(rx);});"# = some false := by kernel_rfl

theorem hook_no_method : checked r#"var rx=/2/m;rx[Symbol.matchAll]=function(){throw new Test262Error();};assert.throws(Test262Error,function(){'x'. matchAll(rx);});"# = some false := by kernel_rfl

end JsProof.Test262.StringFlags.Controls

#print axioms JsProof.Test262.StringFlags.Controls.hook_read
#print axioms JsProof.Test262.StringFlags.Controls.hook_method
#print axioms JsProof.Test262.StringFlags.Controls.hook_borrowed
#print axioms JsProof.Test262.StringFlags.Controls.hook_intercept
#print axioms JsProof.Test262.StringFlags.Controls.hook_unreached
#print axioms JsProof.Test262.StringFlags.Controls.hook_class
#print axioms JsProof.Test262.StringFlags.Controls.hook_no_method
