import Test262RegExpTemplate
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpTemplate.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_source_name : accepted "let RegExp=\"(?<tag>.)\";for(let fl of [\"\"]){let rx=new RegExp(RegExp,fl);assert.sameValue(\"[x]z\",\"xz\".replace(rx,\"[$<tag>]\"));}" = false := by kernel_rfl

theorem excluded_alias_flag : accepted "let pat=\"(?<tag>.)\";for(let pat of [\"\"]){let rx=new RegExp(pat,pat);assert.sameValue(\"[x]z\",\"xz\".replace(rx,\"[$<tag>]\"));}" = false := by kernel_rfl

theorem excluded_alias_rx : accepted "let pat=\"(?<tag>.)\";for(let fl of [\"\"]){let fl=new RegExp(pat,fl);assert.sameValue(\"[x]z\",\"xz\".replace(fl,\"[$<tag>]\"));}" = false := by kernel_rfl

theorem excluded_shadow_assert : accepted "let pat=\"(?<tag>.)\";for(let fl of [\"\"]){let assert=new RegExp(pat,fl);assert.sameValue(\"[x]z\",\"xz\".replace(assert,\"[$<tag>]\"));}" = false := by kernel_rfl

theorem excluded_other_flag : accepted "let pat=\"(?<tag>.)\";for(let fl of [\"\"]){let rx=new RegExp(pat,g);assert.sameValue(\"[x]z\",\"xz\".replace(rx,\"[$<tag>]\"));}" = false := by kernel_rfl

theorem excluded_other_pattern : accepted "let pat=\"(?<tag>.)\";for(let fl of [\"\"]){let rx=new RegExp(q,fl);assert.sameValue(\"[x]z\",\"xz\".replace(rx,\"[$<tag>]\"));}" = false := by kernel_rfl

theorem excluded_other_rx : accepted "let pat=\"(?<tag>.)\";for(let fl of [\"\"]){let rx=new RegExp(pat,fl);assert.sameValue(\"[x]z\",\"xz\".replace(globalThis,\"[$<tag>]\"));}" = false := by kernel_rfl

theorem excluded_extra_set : accepted "let pat=\"(?<tag>.)\";for(let fl of [\"\"]){let rx=new RegExp(pat,fl);rx.lastIndex=1;assert.sameValue(\"[x]z\",\"xz\".replace(rx,\"[$<tag>]\"));}" = false := by kernel_rfl

theorem excluded_empty : accepted "let pat=\"(?<tag>.)\";for(let fl of []){let rx=new RegExp(pat,fl);assert.sameValue(\"[x]z\",\"xz\".replace(rx,\"[$<tag>]\"));}" = false := by kernel_rfl

theorem excluded_assert_tail : accepted "let pat=\"(?<tag>.)\";for(let fl of [\"\"]){let rx=new RegExp(pat,fl);assert.sameValue(\"[x]z\",\"xz\".replace(rx,\"[$<tag>]\"));}assert(false);" = false := by kernel_rfl

end JsProof.Test262.RegExpTemplate.Boundary

#print axioms JsProof.Test262.RegExpTemplate.Boundary.excluded_source_name
#print axioms JsProof.Test262.RegExpTemplate.Boundary.excluded_alias_flag
#print axioms JsProof.Test262.RegExpTemplate.Boundary.excluded_alias_rx
#print axioms JsProof.Test262.RegExpTemplate.Boundary.excluded_shadow_assert
#print axioms JsProof.Test262.RegExpTemplate.Boundary.excluded_other_flag
#print axioms JsProof.Test262.RegExpTemplate.Boundary.excluded_other_pattern
#print axioms JsProof.Test262.RegExpTemplate.Boundary.excluded_other_rx
#print axioms JsProof.Test262.RegExpTemplate.Boundary.excluded_extra_set
#print axioms JsProof.Test262.RegExpTemplate.Boundary.excluded_empty
#print axioms JsProof.Test262.RegExpTemplate.Boundary.excluded_assert_tail
