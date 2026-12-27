import Test262StringEvalVar
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringEvalVar.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem eval_asi : checked r#"if(String(undefined)!== 'undefined'){throw new Test262Error('reply '+(String(undefined)));} if(String(void 0)!== 'undefined'){throw new Test262Error('reply '+(String(void 0)));} if(String(eval('var word'))!== 'undefined'){throw new Test262Error('reply '+(String(eval('var word'))));}"# = some true := by kernel_rfl

theorem eval_explicit : checked r#"if(String(undefined)!== 'undefined'){throw new Test262Error('reply '+(String(undefined)));} if(String(void 0)!== 'undefined'){throw new Test262Error('reply '+(String(void 0)));} if(String(eval('var exposed;'))!== 'undefined'){throw new Test262Error('reply '+(String(eval('var exposed;'))));}"# = some true := by kernel_rfl

theorem eval_decoded : checked r#"if(String(undefined)!== 'undefined'){throw new Test262Error('reply '+(String(undefined)));} if(String(void 0)!== 'undefined'){throw new Test262Error('reply '+(String(void 0)));} if(String(eval('v\u0061r item'))!== 'undefined'){throw new Test262Error('reply '+(String(eval('v\u0061r item'))));}"# = some true := by kernel_rfl

end JsProof.Test262.StringEvalVar.Controls

#print axioms JsProof.Test262.StringEvalVar.Controls.eval_asi
#print axioms JsProof.Test262.StringEvalVar.Controls.eval_explicit
#print axioms JsProof.Test262.StringEvalVar.Controls.eval_decoded
