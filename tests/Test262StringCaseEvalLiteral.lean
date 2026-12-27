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

theorem literal_lower : checked r#"if(eval("\"Alpha\"").toLowerCase() !== "alpha"){throw new Test262Error('incorrect '+eval("\"Alpha\"").toLowerCase());}"# = some true := by kernel_rfl

theorem literal_upper : checked r#"if(eval("'az'").toUpperCase() !== "AZ"){throw new Test262Error('incorrect '+eval("'az'").toUpperCase());}"# = some true := by kernel_rfl

theorem literal_escape : checked r#"if(eval("\"\\u00DF\"").toUpperCase() !== "SS"){throw new Test262Error('incorrect '+eval("\"\\u00DF\"").toUpperCase());}"# = some true := by kernel_rfl

theorem literal_empty : checked r#"if(eval("''").toLowerCase() !== ""){throw new Test262Error('incorrect '+eval("''").toLowerCase());}"# = some true := by kernel_rfl

theorem literal_directive : checked r#"if(eval("\"use strict\"").toUpperCase() !== "USE STRICT"){throw new Test262Error('incorrect '+eval("\"use strict\"").toUpperCase());}"# = some true := by kernel_rfl

theorem literal_nested : checked r#"if(eval("\"he\\\"RE\"").toLowerCase() !== "he\"re"){throw new Test262Error('incorrect '+eval("\"he\\\"RE\"").toLowerCase());}"# = some true := by kernel_rfl

end JsProof.Test262.StringCaseEval.Controls

#print axioms JsProof.Test262.StringCaseEval.Controls.literal_lower
#print axioms JsProof.Test262.StringCaseEval.Controls.literal_upper
#print axioms JsProof.Test262.StringCaseEval.Controls.literal_escape
#print axioms JsProof.Test262.StringCaseEval.Controls.literal_empty
#print axioms JsProof.Test262.StringCaseEval.Controls.literal_directive
#print axioms JsProof.Test262.StringCaseEval.Controls.literal_nested
