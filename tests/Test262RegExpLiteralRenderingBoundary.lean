import Test262RegExpLiteralRendering
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpLiteralRendering.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_asi : accepted "if (/k/.source !== \"k\") { throw\nnew Test262Error(\"first\"); }\nif (/x;/.source !== \"x;\") { throw new Test262Error(\"next\"); }" = false := by kernel_rfl

theorem excluded_comment : accepted "if (/k/.source !== \"k\") { throw /*\n*/ new Test262Error(\"first\"); }\nif (/x;/.source !== \"x;\") { throw new Test262Error(\"next\"); }" = false := by kernel_rfl

theorem excluded_flags : accepted "if (/k/g.source !== \"k\") { throw new Test262Error(\"first\"); }\nif (/x;/.source !== \"x;\") { throw new Test262Error(\"next\"); }" = false := by kernel_rfl

theorem excluded_trailer : accepted "if (/k/.source !== \"k\") { throw new Test262Error(\"first\"); }\nif (/x;/.source !== \"x;\") { throw new Test262Error(\"next\"); };" = false := by kernel_rfl

theorem excluded_loose : accepted "if (/k/.source != \"k\") { throw new Test262Error(\"first\"); }\nif (/x;/.source !== \"x;\") { throw new Test262Error(\"next\"); }" = false := by kernel_rfl

theorem excluded_getter : accepted "assert.sameValue(/m᠎/.flags, \"m\\u180e\");" = false := by kernel_rfl

theorem excluded_eval_alias : accepted "assert.sameValue(foo(\"/m\\u180e/\").source, \"m\\u180e\");" = false := by kernel_rfl

theorem excluded_indirect : accepted "assert.sameValue((0,eval)(\"/m\\u180e/\").source, \"m\\u180e\");" = false := by kernel_rfl

theorem excluded_eval_extra : accepted "assert.sameValue(eval(\"/m\\u180e/;\").source, \"m\\u180e\");" = false := by kernel_rfl

end JsProof.Test262.RegExpLiteralRendering.Boundary

#print axioms JsProof.Test262.RegExpLiteralRendering.Boundary.excluded_asi
#print axioms JsProof.Test262.RegExpLiteralRendering.Boundary.excluded_comment
#print axioms JsProof.Test262.RegExpLiteralRendering.Boundary.excluded_flags
#print axioms JsProof.Test262.RegExpLiteralRendering.Boundary.excluded_trailer
#print axioms JsProof.Test262.RegExpLiteralRendering.Boundary.excluded_loose
#print axioms JsProof.Test262.RegExpLiteralRendering.Boundary.excluded_getter
#print axioms JsProof.Test262.RegExpLiteralRendering.Boundary.excluded_eval_alias
#print axioms JsProof.Test262.RegExpLiteralRendering.Boundary.excluded_indirect
#print axioms JsProof.Test262.RegExpLiteralRendering.Boundary.excluded_eval_extra
