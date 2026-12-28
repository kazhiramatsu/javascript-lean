import Test262RegExpLine
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpLine.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_receiver : accepted "assert.throws(SyntaxError,function(){globalThis.eval(\"/\\n/\");});" = false := by kernel_rfl

theorem excluded_indirect : accepted "assert.throws(SyntaxError,function(){(0,eval)(\"/\\n/\");});" = false := by kernel_rfl

theorem excluded_alias : accepted "assert.throws(SyntaxError,function(){other(\"/\\n/\");});" = false := by kernel_rfl

theorem excluded_kind : accepted "assert.throws(Error,function(){eval(\"/\\n/\");});" = false := by kernel_rfl

theorem excluded_argument : accepted "assert.throws(SyntaxError,function(eval){eval(\"/\\n/\");});" = false := by kernel_rfl

theorem excluded_suffix : accepted "assert.throws(SyntaxError,function(){eval(\"/\\n/\");});\n0;" = false := by kernel_rfl

theorem excluded_shadow : accepted "try { eval(\"/x\\r/\").source; throw new Test262Error(\"found \" + (eval(\"/x\\r/\").source)); }\ncatch (SyntaxError) { if ((SyntaxError instanceof SyntaxError) !== true) { throw new Test262Error(\"unexpected \" + (SyntaxError)); } }" = false := by kernel_rfl

theorem excluded_compare : accepted "try { eval(\"/x\\r/\").source; throw new Test262Error(\"found \" + (eval(\"/x\\r/\").source)); }\ncatch (caught) { if ((caught instanceof SyntaxError) === true) { throw new Test262Error(\"unexpected \" + (caught)); } }" = false := by kernel_rfl

theorem excluded_rethrow : accepted "try { eval(\"/x\\r/\").source; throw new Test262Error(\"found \" + (eval(\"/x\\r/\").source)); }\ncatch (caught) { if ((caught instanceof SyntaxError) !== true) { throw new Test262Error(\"unexpected \" + (other)); } }" = false := by kernel_rfl

theorem excluded_newline : accepted "try { eval(\"/x\\r/\").source; throw\nnew Test262Error(\"found \" + (eval(\"/x\\r/\").source)); }\ncatch (caught) { if ((caught instanceof SyntaxError) !== true) { throw new Test262Error(\"unexpected \" + (caught)); } }" = false := by kernel_rfl

theorem excluded_comment : accepted "try { eval(\"/x\\r/\").source; throw/*\n*/new Test262Error(\"found \" + (eval(\"/x\\r/\").source)); }\ncatch (caught) { if ((caught instanceof SyntaxError) !== true) { throw new Test262Error(\"unexpected \" + (caught)); } }" = false := by kernel_rfl

theorem excluded_second : accepted "try { eval(\"/x\\r/\").source; throw new Test262Error(\"found \" + (eval(\"/y\\r/\").source)); }\ncatch (caught) { if ((caught instanceof SyntaxError) !== true) { throw new Test262Error(\"unexpected \" + (caught)); } }" = false := by kernel_rfl

end JsProof.Test262.RegExpLine.Boundary

#print axioms JsProof.Test262.RegExpLine.Boundary.excluded_receiver
#print axioms JsProof.Test262.RegExpLine.Boundary.excluded_indirect
#print axioms JsProof.Test262.RegExpLine.Boundary.excluded_alias
#print axioms JsProof.Test262.RegExpLine.Boundary.excluded_kind
#print axioms JsProof.Test262.RegExpLine.Boundary.excluded_argument
#print axioms JsProof.Test262.RegExpLine.Boundary.excluded_suffix
#print axioms JsProof.Test262.RegExpLine.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpLine.Boundary.excluded_compare
#print axioms JsProof.Test262.RegExpLine.Boundary.excluded_rethrow
#print axioms JsProof.Test262.RegExpLine.Boundary.excluded_newline
#print axioms JsProof.Test262.RegExpLine.Boundary.excluded_comment
#print axioms JsProof.Test262.RegExpLine.Boundary.excluded_second
