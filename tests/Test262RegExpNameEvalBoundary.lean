import Test262RegExpNameEval
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpNameEval.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_trailing : accepted "assert.throws(SyntaxError, () => eval(\"/(?<5bad>.)/u; doOther()\"), \"group label\");" = false := by kernel_rfl

theorem excluded_opening : accepted "assert.throws(SyntaxError, () => eval(\"//(?<5bad>.)/u\"), \"group label\");" = false := by kernel_rfl

theorem excluded_line : accepted "assert.throws(SyntaxError, () => eval(\"/(?<b\\n>.)/u\"), \"group label\");" = false := by kernel_rfl

theorem excluded_lookbehind : accepted "assert.throws(SyntaxError, () => eval(\"/(?<=p>z)/u\"), \"group label\");" = false := by kernel_rfl

theorem excluded_unclosed : accepted "assert.throws(SyntaxError, () => eval(\"/(?<99.)/u\"), \"group label\");" = false := by kernel_rfl

theorem excluded_flags : accepted "assert.throws(SyntaxError, () => eval(\"/(?<bad>.)/uu\"), \"group label\");" = false := by kernel_rfl

theorem excluded_indirect : accepted "assert.throws(SyntaxError, () => (0,eval)(\"/(?<bad>.)/u\"), \"group label\");" = false := by kernel_rfl

theorem excluded_line_arrow : accepted "assert.throws(SyntaxError, ()\n=> eval(\"/(?<bad>.)/u\"), \"group label\");" = false := by kernel_rfl

theorem excluded_wrong_error : accepted "assert.throws(TypeError, () => eval(\"/(?<1>.)/u\"), \"group label\");" = false := by kernel_rfl

theorem excluded_follow : accepted "assert.throws(SyntaxError, () => eval(\"/(?<2>.)/u\"), \"group label\");f();" = false := by kernel_rfl

end JsProof.Test262.RegExpNameEval.Boundary

#print axioms JsProof.Test262.RegExpNameEval.Boundary.excluded_trailing
#print axioms JsProof.Test262.RegExpNameEval.Boundary.excluded_opening
#print axioms JsProof.Test262.RegExpNameEval.Boundary.excluded_line
#print axioms JsProof.Test262.RegExpNameEval.Boundary.excluded_lookbehind
#print axioms JsProof.Test262.RegExpNameEval.Boundary.excluded_unclosed
#print axioms JsProof.Test262.RegExpNameEval.Boundary.excluded_flags
#print axioms JsProof.Test262.RegExpNameEval.Boundary.excluded_indirect
#print axioms JsProof.Test262.RegExpNameEval.Boundary.excluded_line_arrow
#print axioms JsProof.Test262.RegExpNameEval.Boundary.excluded_wrong_error
#print axioms JsProof.Test262.RegExpNameEval.Boundary.excluded_follow
