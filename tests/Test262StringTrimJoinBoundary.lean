import Test262StringTrimJoin
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringTrimJoin.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_numeric : accepted "var first=2+3;var next=' '+first+' ';assert.sameValue(next.trim(),first,'retained');" = false := by kernel_rfl

theorem excluded_nonempty : accepted "var first=''+{k:0};var next=' '+first+' ';assert.sameValue(next.trim(),first,'retained');" = false := by kernel_rfl

theorem excluded_unknown : accepted "var first=''+absent;var next=' '+first+' ';assert.sameValue(next.trim(),first,'retained');" = false := by kernel_rfl

theorem excluded_self : accepted "var first=''+first;var next=' '+first+' ';assert.sameValue(next.trim(),first,'retained');" = false := by kernel_rfl

theorem excluded_reuse : accepted "var first='z';var first=' '+first+' ';assert.sameValue(first.trim(),first,'retained');" = false := by kernel_rfl

theorem excluded_later : accepted "var first='Z';var next=' '+next;assert.sameValue(next.trim(),first,'retained');" = false := by kernel_rfl

theorem excluded_guard : accepted "var first='z';var next=' '+first+' ';assert.sameValue(next.trimStart(),first,'retained');" = false := by kernel_rfl

theorem excluded_trailing : accepted "var first='y';var next=' '+first+' ';assert.sameValue(next.trim(),first,'retained');first='';" = false := by kernel_rfl

end JsProof.Test262.StringTrimJoin.Boundary

#print axioms JsProof.Test262.StringTrimJoin.Boundary.excluded_numeric
#print axioms JsProof.Test262.StringTrimJoin.Boundary.excluded_nonempty
#print axioms JsProof.Test262.StringTrimJoin.Boundary.excluded_unknown
#print axioms JsProof.Test262.StringTrimJoin.Boundary.excluded_self
#print axioms JsProof.Test262.StringTrimJoin.Boundary.excluded_reuse
#print axioms JsProof.Test262.StringTrimJoin.Boundary.excluded_later
#print axioms JsProof.Test262.StringTrimJoin.Boundary.excluded_guard
#print axioms JsProof.Test262.StringTrimJoin.Boundary.excluded_trailing
