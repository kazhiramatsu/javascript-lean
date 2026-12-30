import Test262RegExpRangeEval
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpRangeEval.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := RegExpRangeEval.lexAll s | return false
  return (RegExpRangeEval.parse ts).isSome

theorem excluded_caret : admitted r#"assert.throws(SyntaxError,()=>eval(`/[^-\\w]/u`));"# = false := by kernel_rfl
theorem excluded_legacy : admitted r#"assert.throws(SyntaxError,()=>eval(`/[\\s-z]/`));"# = false := by kernel_rfl
theorem excluded_unread : admitted r#"assert.throws(SyntaxError,()=>eval(`/[a-]/u`));"# = false := by kernel_rfl
theorem excluded_hole : admitted r#"assert.throws(SyntaxError,()=>eval(`/[a-${x}]/u`));"# = false := by kernel_rfl
theorem excluded_wrongName : admitted r#"assert.throws(SyntaxError,()=>ev_al(`/[z-a]/u`));"# = false := by kernel_rfl
theorem excluded_line : admitted r#"assert.throws(SyntaxError,()
=>eval(`/[z-a]/u`));"# = false := by kernel_rfl
theorem excluded_tail : admitted r#"assert.throws(SyntaxError,()=>eval(`/[z-a]/u;0`));"# = false := by kernel_rfl
theorem excluded_partial_escape : admitted r#"assert.throws(SyntaxError,()=>eval(`/[\\u00-\\w]/u`));"# = false := by kernel_rfl

#print axioms JsProof.Test262.RegExpRangeEval.Boundary.excluded_caret
#print axioms JsProof.Test262.RegExpRangeEval.Boundary.excluded_legacy
#print axioms JsProof.Test262.RegExpRangeEval.Boundary.excluded_unread
#print axioms JsProof.Test262.RegExpRangeEval.Boundary.excluded_hole
#print axioms JsProof.Test262.RegExpRangeEval.Boundary.excluded_wrongName
#print axioms JsProof.Test262.RegExpRangeEval.Boundary.excluded_line
#print axioms JsProof.Test262.RegExpRangeEval.Boundary.excluded_tail
#print axioms JsProof.Test262.RegExpRangeEval.Boundary.excluded_partial_escape

end JsProof.Test262.RegExpRangeEval.Boundary
