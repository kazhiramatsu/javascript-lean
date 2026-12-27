import Test262StringEvalVar
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringEvalVar.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_initialized : accepted "if(String(undefined)!== 'undefined'){throw new Test262Error('reply '+(String(undefined)));} if(String(void 0)!== 'undefined'){throw new Test262Error('reply '+(String(void 0)));} if(String(eval('var a=1;'))!== 'undefined'){throw new Test262Error('reply '+(String(eval('var a=1;'))));}" = false := by kernel_rfl

theorem excluded_extra : accepted "if(String(undefined)!== 'undefined'){throw new Test262Error('reply '+(String(undefined)));} if(String(void 0)!== 'undefined'){throw new Test262Error('reply '+(String(void 0)));} if(String(eval('var key;1'))!== 'undefined'){throw new Test262Error('reply '+(String(eval('var key;1'))));}" = false := by kernel_rfl

theorem excluded_syntax : accepted "if(String(undefined)!== 'undefined'){throw new Test262Error('reply '+(String(undefined)));} if(String(void 0)!== 'undefined'){throw new Test262Error('reply '+(String(void 0)));} if(String(eval('var 12'))!== 'undefined'){throw new Test262Error('reply '+(String(eval('var 12'))));}" = false := by kernel_rfl

theorem excluded_strict : accepted "if(String(undefined)!== 'undefined'){throw new Test262Error('reply '+(String(undefined)));} if(String(void 0)!== 'undefined'){throw new Test262Error('reply '+(String(void 0)));} if(String(eval('var yield'))!== 'undefined'){throw new Test262Error('reply '+(String(eval('var yield'))));}" = false := by kernel_rfl

theorem excluded_arguments : accepted "if(String(undefined)!== 'undefined'){throw new Test262Error('reply '+(String(undefined)));} if(String(void 0)!== 'undefined'){throw new Test262Error('reply '+(String(void 0)));} if(String(eval('var arguments'))!== 'undefined'){throw new Test262Error('reply '+(String(eval('var arguments'))));}" = false := by kernel_rfl

theorem excluded_intrinsic : accepted "if(String(undefined)!== 'undefined'){throw new Test262Error('reply '+(String(undefined)));} if(String(void 0)!== 'undefined'){throw new Test262Error('reply '+(String(void 0)));} if(String(eval('var String'))!== 'undefined'){throw new Test262Error('reply '+(String(eval('var String'))));}" = false := by kernel_rfl

theorem excluded_shadow : accepted "if(String(undefined)!== 'undefined'){throw new Test262Error('reply '+(String(undefined)));} if(String(void 0)!== 'undefined'){throw new Test262Error('reply '+(String(void 0)));} if(String(eval('var eval'))!== 'undefined'){throw new Test262Error('reply '+(String(eval('var eval'))));}" = false := by kernel_rfl

theorem excluded_indirect : accepted "if(String(undefined)!== 'undefined'){throw new Test262Error('reply '+(String(undefined)));} if(String(void 0)!== 'undefined'){throw new Test262Error('reply '+(String(void 0)));} if(String((0,eval)('var word'))!== 'undefined'){throw new Test262Error('reply '+(String((0,eval)('var word'))));}" = false := by kernel_rfl

theorem excluded_later : accepted "if(String(undefined)!== 'undefined'){throw new Test262Error('reply '+(String(undefined)));} if(String(void 0)!== 'undefined'){throw new Test262Error('reply '+(String(void 0)));} if(String(eval('var word'))!== 'undefined'){throw new Test262Error('reply '+(String(eval('var word'))));}word=4;" = false := by kernel_rfl

theorem excluded_changed : accepted "if(String(undefined)!== 'undefined'){throw new Test262Error('reply '+(String(undefined)));} if(String(void call())!== 'undefined'){throw new Test262Error('reply '+(String(void 0)));} if(String(eval('var word'))!== 'undefined'){throw new Test262Error('reply '+(String(eval('var word'))));}" = false := by kernel_rfl

theorem excluded_code : accepted "if(String(undefined)!== 'undefined'){throw new Test262Error('reply '+(String(undefined)));} if(String(void 0)!== 'undefined'){throw new Test262Error('reply '+(String(void 0)));} if(String(eval('var a;throw 1;'))!== 'undefined'){throw new Test262Error('reply '+(String(eval('var a;throw 1;'))));}" = false := by kernel_rfl

end JsProof.Test262.StringEvalVar.Boundary

#print axioms JsProof.Test262.StringEvalVar.Boundary.excluded_initialized
#print axioms JsProof.Test262.StringEvalVar.Boundary.excluded_extra
#print axioms JsProof.Test262.StringEvalVar.Boundary.excluded_syntax
#print axioms JsProof.Test262.StringEvalVar.Boundary.excluded_strict
#print axioms JsProof.Test262.StringEvalVar.Boundary.excluded_arguments
#print axioms JsProof.Test262.StringEvalVar.Boundary.excluded_intrinsic
#print axioms JsProof.Test262.StringEvalVar.Boundary.excluded_shadow
#print axioms JsProof.Test262.StringEvalVar.Boundary.excluded_indirect
#print axioms JsProof.Test262.StringEvalVar.Boundary.excluded_later
#print axioms JsProof.Test262.StringEvalVar.Boundary.excluded_changed
#print axioms JsProof.Test262.StringEvalVar.Boundary.excluded_code
