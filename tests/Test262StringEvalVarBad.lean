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

theorem bad_binding : checked r#"if(String(undefined)!== 'wrong'){throw new Test262Error('reply '+(String(undefined)));} if(String(void 0)!== 'undefined'){throw new Test262Error('reply '+(String(void 0)));} if(String(eval('var key'))!== 'undefined'){throw new Test262Error('reply '+(String(eval('var key'))));}"# = some false := by kernel_rfl

theorem bad_void : checked r#"if(String(undefined)!== 'undefined'){throw new Test262Error('reply '+(String(undefined)));} if(String(void 0)!== 'wrong'){throw new Test262Error('reply '+(String(void 0)));} if(String(eval('var key;'))!== 'undefined'){throw new Test262Error('reply '+(String(eval('var key;'))));}"# = some false := by kernel_rfl

theorem bad_eval : checked r#"if(String(undefined)!== 'undefined'){throw new Test262Error('reply '+(String(undefined)));} if(String(void 0)!== 'undefined'){throw new Test262Error('reply '+(String(void 0)));} if(String(eval('var key'))!== 'wrong'){throw new Test262Error('reply '+(String(eval('var key'))));}"# = some false := by kernel_rfl

end JsProof.Test262.StringEvalVar.Controls

#print axioms JsProof.Test262.StringEvalVar.Controls.bad_binding
#print axioms JsProof.Test262.StringEvalVar.Controls.bad_void
#print axioms JsProof.Test262.StringEvalVar.Controls.bad_eval
