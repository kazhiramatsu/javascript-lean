import Test262StringCaseEval
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringCaseEval.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem errors_case : checked r#"if(eval("'A'").toLowerCase() !== "A"){throw new Test262Error('incorrect '+eval("'A'").toLowerCase());}"# = some false := by kernel_rfl

theorem errors_outer : checked r#"if(eval("\"x\"").toLowerCase() !== "\"x\""){throw new Test262Error('incorrect '+eval("\"x\"").toLowerCase());}"# = some false := by kernel_rfl

theorem errors_escape : checked r#"if(eval("\"\\u03A3\"").toLowerCase() !== "ς"){throw new Test262Error('incorrect '+eval("\"\\u03A3\"").toLowerCase());}"# = some false := by kernel_rfl

end JsProof.Test262.StringCaseEval.Controls

#print axioms JsProof.Test262.StringCaseEval.Controls.errors_case
#print axioms JsProof.Test262.StringCaseEval.Controls.errors_outer
#print axioms JsProof.Test262.StringCaseEval.Controls.errors_escape
