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

theorem bad_callable : checked r#"var r=/z/;assert.sameValue(typeof r,'function');"# = some false := by kernel_rfl

theorem bad_chain : checked r#"var r=new RegExp();assert.sameValue(r instanceof Function,true);"# = some false := by kernel_rfl

theorem bad_new : checked r#"try{throw new Test262Error('unexpected'+(new /abc/()));}catch(problem){assert.sameValue(problem instanceof RegExp,true);}"# = some false := by kernel_rfl

theorem bad_ctor : checked r#"try{throw new Test262Error('unexpected'+(RegExp('x')()));}catch(problem){assert.sameValue(problem.constructor,RegExp);}"# = some false := by kernel_rfl

theorem bad_shadow : checked r#"assert.sameValue(RegExp.prototype.isPrototypeOf(RegExp),true);"# = some false := by kernel_rfl

end JsProof.Test262.RegExpKind.Controls

#print axioms JsProof.Test262.RegExpKind.Controls.bad_callable
#print axioms JsProof.Test262.RegExpKind.Controls.bad_chain
#print axioms JsProof.Test262.RegExpKind.Controls.bad_new
#print axioms JsProof.Test262.RegExpKind.Controls.bad_ctor
#print axioms JsProof.Test262.RegExpKind.Controls.bad_shadow
