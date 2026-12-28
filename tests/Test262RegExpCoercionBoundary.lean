import Test262RegExpCoercion
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpCoercion.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_catch_name : accepted "try{throw new Test262Error('continued'+(new RegExp('x',false)));}catch(other){assert.sameValue(reason instanceof SyntaxError,true);}" = false := by kernel_rfl

theorem excluded_shadow : accepted "try{throw new Test262Error('continued'+(new RegExp('x',false)));}catch(SyntaxError){assert.sameValue(SyntaxError instanceof SyntaxError,true);}" = false := by kernel_rfl

theorem excluded_external : accepted "try{throw new Test262Error('continued'+(new RegExp('x',missing)));}catch(reason){assert.sameValue(reason instanceof SyntaxError,true);}" = false := by kernel_rfl

theorem excluded_duplicate : accepted "try{throw new Test262Error('continued'+(new RegExp({toString:void 0,toString(){throw 'dup';}})));}catch(reason){assert.sameValue(reason,'dup');}" = false := by kernel_rfl

theorem excluded_computed : accepted "try{throw new Test262Error('continued'+(new RegExp({[Symbol.match](){throw 'match';}})));}catch(reason){assert.sameValue(reason,'match');}" = false := by kernel_rfl

theorem excluded_throw_line : accepted "try{throw\nnew Test262Error('continued'+(new RegExp('x',false)));}catch(reason){assert.sameValue(reason instanceof SyntaxError,true);}" = false := by kernel_rfl

theorem excluded_return_line : accepted "try{throw new Test262Error('continued'+(new RegExp({toString:function(){return/*\n*/'x';}},true)));}catch(reason){assert.sameValue(reason instanceof SyntaxError,true);}" = false := by kernel_rfl

theorem excluded_trailing : accepted "try{throw new Test262Error('continued'+(new RegExp('x',false)));}catch(reason){assert.sameValue(reason instanceof SyntaxError,true);}touch();" = false := by kernel_rfl

theorem excluded_call : accepted "try{throw new Test262Error('continued'+(new RegExp(input())));}catch(reason){assert.sameValue(reason,'value');}" = false := by kernel_rfl

theorem excluded_mismatch : accepted "try{throw new Test262Error('continued'+(new RegExp('x',f)));}catch(reason){assert.sameValue(reason instanceof SyntaxError,true);}var g;" = false := by kernel_rfl

theorem excluded_harness : accepted "try{throw new OtherError('continued'+(new RegExp('x',false)));}catch(reason){assert.sameValue(reason instanceof SyntaxError,true);}" = false := by kernel_rfl

theorem excluded_extra : accepted "try{throw new Test262Error('continued'+(new RegExp('x',false,void 0)));}catch(reason){assert.sameValue(reason instanceof SyntaxError,true);}" = false := by kernel_rfl

end JsProof.Test262.RegExpCoercion.Boundary

#print axioms JsProof.Test262.RegExpCoercion.Boundary.excluded_catch_name
#print axioms JsProof.Test262.RegExpCoercion.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpCoercion.Boundary.excluded_external
#print axioms JsProof.Test262.RegExpCoercion.Boundary.excluded_duplicate
#print axioms JsProof.Test262.RegExpCoercion.Boundary.excluded_computed
#print axioms JsProof.Test262.RegExpCoercion.Boundary.excluded_throw_line
#print axioms JsProof.Test262.RegExpCoercion.Boundary.excluded_return_line
#print axioms JsProof.Test262.RegExpCoercion.Boundary.excluded_trailing
#print axioms JsProof.Test262.RegExpCoercion.Boundary.excluded_call
#print axioms JsProof.Test262.RegExpCoercion.Boundary.excluded_mismatch
#print axioms JsProof.Test262.RegExpCoercion.Boundary.excluded_harness
#print axioms JsProof.Test262.RegExpCoercion.Boundary.excluded_extra
