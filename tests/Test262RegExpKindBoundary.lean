import Test262RegExpKind
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpKind.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_regular : accepted "try{throw new Test262Error('unexpected'+(new RegExp('a')));}catch(problem){assert.sameValue(problem instanceof TypeError,true);}" = false := by kernel_rfl

theorem excluded_not_nested : accepted "try{throw new Test262Error('unexpected'+(new RegExp()));}catch(problem){assert.sameValue(problem instanceof TypeError,true);}" = false := by kernel_rfl

theorem excluded_prim : accepted "try{throw new Test262Error('unexpected'+(RegExp('q')));}catch(problem){assert.sameValue(problem instanceof TypeError,true);}" = false := by kernel_rfl

theorem excluded_call_args : accepted "try{throw new Test262Error('unexpected'+(/x/(f())));}catch(problem){assert.sameValue(problem instanceof TypeError,true);}" = false := by kernel_rfl

theorem excluded_shadow : accepted "try{throw new Test262Error('unexpected'+(/y/()));}catch(TypeError){assert.sameValue(TypeError instanceof TypeError,true);}" = false := by kernel_rfl

theorem excluded_unknown : accepted "try{throw new Test262Error('unexpected'+(/x/()));}catch(problem){assert.sameValue(other instanceof TypeError,true);}" = false := by kernel_rfl

theorem excluded_catch_read : accepted "try{throw new Test262Error('unexpected'+(new /x/()));}catch(problem){assert.sameValue(problem instanceof Unknown,true);}" = false := by kernel_rfl

theorem excluded_trailing : accepted "try{throw new Test262Error('unexpected'+(/k/()));}catch(problem){assert.sameValue(problem instanceof TypeError,true);}after();" = false := by kernel_rfl

theorem excluded_binding : accepted "var RegExp=/t/;assert.sameValue(typeof RegExp,'object');" = false := by kernel_rfl

theorem excluded_shape : accepted "var r=/t/;assert.sameValue(typeof s,'object');" = false := by kernel_rfl

theorem excluded_empty : accepted "var r=/t/;" = false := by kernel_rfl

theorem excluded_throw_line : accepted "try{throw/*\r*/new Test262Error('unexpected'+(/k/()));}catch(problem){assert.sameValue(problem instanceof TypeError,true);}" = false := by kernel_rfl

end JsProof.Test262.RegExpKind.Boundary

#print axioms JsProof.Test262.RegExpKind.Boundary.excluded_regular
#print axioms JsProof.Test262.RegExpKind.Boundary.excluded_not_nested
#print axioms JsProof.Test262.RegExpKind.Boundary.excluded_prim
#print axioms JsProof.Test262.RegExpKind.Boundary.excluded_call_args
#print axioms JsProof.Test262.RegExpKind.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpKind.Boundary.excluded_unknown
#print axioms JsProof.Test262.RegExpKind.Boundary.excluded_catch_read
#print axioms JsProof.Test262.RegExpKind.Boundary.excluded_trailing
#print axioms JsProof.Test262.RegExpKind.Boundary.excluded_binding
#print axioms JsProof.Test262.RegExpKind.Boundary.excluded_shape
#print axioms JsProof.Test262.RegExpKind.Boundary.excluded_empty
#print axioms JsProof.Test262.RegExpKind.Boundary.excluded_throw_line
