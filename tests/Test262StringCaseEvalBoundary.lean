import Test262StringCaseEval
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringCaseEval.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_statements : accepted "if(eval(\"\\\"a\\\";\\\"b\\\"\").toLowerCase() !== \"b\"){throw new Test262Error('incorrect '+eval(\"\\\"a\\\";\\\"b\\\"\").toLowerCase());}" = false := by kernel_rfl

theorem excluded_whitespace : accepted "if(eval(\"\\\"a\\\" \").toLowerCase() !== \"a\"){throw new Test262Error('incorrect '+eval(\"\\\"a\\\" \").toLowerCase());}" = false := by kernel_rfl

theorem excluded_next : accepted "if(eval(\"\\\"a\\\";run()\").toLowerCase() !== \"\"){throw new Test262Error('incorrect '+eval(\"\\\"a\\\";run()\").toLowerCase());}" = false := by kernel_rfl

theorem excluded_name : accepted "if(eval(\"value\").toLowerCase() !== \"\"){throw new Test262Error('incorrect '+eval(\"value\").toLowerCase());}" = false := by kernel_rfl

theorem excluded_indirect : accepted "if((0,eval)(\"\\\"b\\\"\").toLowerCase() !== \"b\"){throw new Test262Error('incorrect '+eval(\"\\\"b\\\"\").toLowerCase());}" = false := by kernel_rfl

theorem excluded_trailing : accepted "if(eval(\"\\\"b\\\"\").toLowerCase() !== \"b\"){throw new Test262Error('incorrect '+eval(\"\\\"b\\\"\").toLowerCase());}run();" = false := by kernel_rfl

theorem excluded_unfinished : accepted "if(eval(\"'x\").toLowerCase() !== \"x\"){throw new Test262Error('incorrect '+eval(\"'x\").toLowerCase());}" = false := by kernel_rfl

theorem excluded_template : accepted "if(eval(\"`x`\").toLowerCase() !== \"x\"){throw new Test262Error('incorrect '+eval(\"`x`\").toLowerCase());}" = false := by kernel_rfl

theorem excluded_non_ascii : accepted "if(eval(\"'é'\").toLowerCase() !== \"é\"){throw new Test262Error('incorrect '+eval(\"'é'\").toLowerCase());}" = false := by kernel_rfl

theorem excluded_numeric : accepted "if(eval(\"'\\\\1'\").toLowerCase() !== \"a\"){throw new Test262Error('incorrect '+eval(\"'\\\\1'\").toLowerCase());}" = false := by kernel_rfl

theorem excluded_shadow : accepted "var eval=fn;if(eval(\"\\\"b\\\"\").toLowerCase() !== \"b\"){throw new Test262Error('incorrect '+eval(\"\\\"b\\\"\").toLowerCase());}" = false := by kernel_rfl

theorem excluded_alias : accepted "if(read(\"\\\"a\\\"\").toLowerCase() !== \"a\"){throw new Test262Error('incorrect '+eval(\"\\\"a\\\"\").toLowerCase());}" = false := by kernel_rfl

end JsProof.Test262.StringCaseEval.Boundary

#print axioms JsProof.Test262.StringCaseEval.Boundary.excluded_statements
#print axioms JsProof.Test262.StringCaseEval.Boundary.excluded_whitespace
#print axioms JsProof.Test262.StringCaseEval.Boundary.excluded_next
#print axioms JsProof.Test262.StringCaseEval.Boundary.excluded_name
#print axioms JsProof.Test262.StringCaseEval.Boundary.excluded_indirect
#print axioms JsProof.Test262.StringCaseEval.Boundary.excluded_trailing
#print axioms JsProof.Test262.StringCaseEval.Boundary.excluded_unfinished
#print axioms JsProof.Test262.StringCaseEval.Boundary.excluded_template
#print axioms JsProof.Test262.StringCaseEval.Boundary.excluded_non_ascii
#print axioms JsProof.Test262.StringCaseEval.Boundary.excluded_numeric
#print axioms JsProof.Test262.StringCaseEval.Boundary.excluded_shadow
#print axioms JsProof.Test262.StringCaseEval.Boundary.excluded_alias
