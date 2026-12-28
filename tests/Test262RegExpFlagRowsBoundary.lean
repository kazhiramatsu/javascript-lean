import Test262RegExpFlagRows
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpFlagRows.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_pattern : accepted "new RegExp('a',\"gi\");" = false := by kernel_rfl

theorem excluded_missing : accepted "new RegExp('');" = false := by kernel_rfl

theorem excluded_expression : accepted "assert.throws(SyntaxError,()=>new RegExp('','v'+'v'),\"invalid\");" = false := by kernel_rfl

theorem excluded_arrow_line : accepted "assert.throws(SyntaxError,()\n=>new RegExp('',\"gg\"),\"invalid\");" = false := by kernel_rfl

theorem excluded_arrow_comment : accepted "assert.throws(SyntaxError,()/*\n*/=>new RegExp('',\"gg\"),\"invalid\");" = false := by kernel_rfl

theorem excluded_wrong_class : accepted "assert.throws(TypeError,()=>new RegExp('',\"gg\"),\"invalid\");" = false := by kernel_rfl

theorem excluded_callback_body : accepted "assert.throws(SyntaxError,function()new RegExp('',\"ii\"),\"invalid\");" = false := by kernel_rfl

theorem excluded_callback_arg : accepted "assert.throws(SyntaxError,(RegExp)=>new RegExp('',\"gg\"),\"invalid\");" = false := by kernel_rfl

theorem excluded_coercion : accepted "assert.throws(SyntaxError,()=>new RegExp('',{}),\"invalid\");" = false := by kernel_rfl

theorem excluded_indirect : accepted "RegExp('',\"u\");" = false := by kernel_rfl

theorem excluded_tail : accepted "assert.throws(SyntaxError,()=>new RegExp('',\"uv\"),\"invalid\");post();" = false := by kernel_rfl

end JsProof.Test262.RegExpFlagRows.Boundary

#print axioms JsProof.Test262.RegExpFlagRows.Boundary.excluded_pattern
#print axioms JsProof.Test262.RegExpFlagRows.Boundary.excluded_missing
#print axioms JsProof.Test262.RegExpFlagRows.Boundary.excluded_expression
#print axioms JsProof.Test262.RegExpFlagRows.Boundary.excluded_arrow_line
#print axioms JsProof.Test262.RegExpFlagRows.Boundary.excluded_arrow_comment
#print axioms JsProof.Test262.RegExpFlagRows.Boundary.excluded_wrong_class
#print axioms JsProof.Test262.RegExpFlagRows.Boundary.excluded_callback_body
#print axioms JsProof.Test262.RegExpFlagRows.Boundary.excluded_callback_arg
#print axioms JsProof.Test262.RegExpFlagRows.Boundary.excluded_coercion
#print axioms JsProof.Test262.RegExpFlagRows.Boundary.excluded_indirect
#print axioms JsProof.Test262.RegExpFlagRows.Boundary.excluded_tail
