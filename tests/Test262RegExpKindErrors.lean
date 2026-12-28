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

theorem errors_call : checked r#"try{throw new Test262Error('unexpected'+(/h+/()));}catch(problem){assert.sameValue(problem instanceof TypeError,true);}"# = some true := by kernel_rfl

theorem errors_invoke : checked r#"try{throw new Test262Error('unexpected'+(RegExp('x','i')()));}catch(problem){assert.sameValue(problem.constructor,TypeError);}"# = some true := by kernel_rfl

theorem errors_direct : checked r#"try{throw new Test262Error('unexpected'+(new RegExp('a')()));}catch(problem){assert.sameValue(typeof problem,'object');}"# = some true := by kernel_rfl

theorem errors_new : checked r#"try{throw new Test262Error('unexpected'+(new /z*/()));}catch(problem){assert.sameValue(problem instanceof TypeError,true);}"# = some true := by kernel_rfl

theorem errors_nested : checked r#"try{throw new Test262Error('unexpected'+(new new RegExp()));}catch(problem){assert.sameValue(problem instanceof TypeError,true);}"# = some true := by kernel_rfl

theorem errors_double : checked r#"try{throw new Test262Error('unexpected'+(new new RegExp('x')()));}catch(problem){assert.sameValue(problem instanceof RegExp,false);}"# = some true := by kernel_rfl

theorem errors_chain : checked r#"try{throw new Test262Error('unexpected'+(new /k/));}catch(problem){assert.sameValue(Object.prototype.isPrototypeOf(problem),true);}"# = some true := by kernel_rfl

end JsProof.Test262.RegExpKind.Controls

#print axioms JsProof.Test262.RegExpKind.Controls.errors_call
#print axioms JsProof.Test262.RegExpKind.Controls.errors_invoke
#print axioms JsProof.Test262.RegExpKind.Controls.errors_direct
#print axioms JsProof.Test262.RegExpKind.Controls.errors_new
#print axioms JsProof.Test262.RegExpKind.Controls.errors_nested
#print axioms JsProof.Test262.RegExpKind.Controls.errors_double
#print axioms JsProof.Test262.RegExpKind.Controls.errors_chain
