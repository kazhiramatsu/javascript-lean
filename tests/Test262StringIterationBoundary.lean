import Test262StringIteration
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringIteration.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_shadow : accepted "var Symbol='2';var stream=s[Symbol.iterator]();var reply;reply=stream.next();assert.sameValue(reply.value,'2','chunk');assert.sameValue(reply.done,false);" = false := by kernel_rfl

theorem excluded_alias : accepted "var s='2';var stream=s[Symbol.iterator]();var stream;stream=stream.next();assert.sameValue(stream.value,'2','chunk');assert.sameValue(stream.done,false);" = false := by kernel_rfl

theorem excluded_member : accepted "var s='2';var stream=s[Symbol.matchAll]();var reply;reply=stream.next();assert.sameValue(reply.value,'2','chunk');assert.sameValue(reply.done,false);" = false := by kernel_rfl

theorem excluded_arguments : accepted "var s='2';var stream=s[Symbol.iterator]();var reply;reply=stream.next(1);assert.sameValue(reply.value,'2','chunk');assert.sameValue(reply.done,false);" = false := by kernel_rfl

theorem excluded_wrong_read : accepted "var s='2';var stream=s[Symbol.iterator]();var reply;reply=stream.next();assert.sameValue(stream.value,'2','chunk');assert.sameValue(reply.done,false);" = false := by kernel_rfl

theorem excluded_mutate : accepted "var s='2';var stream=s[Symbol.iterator]();var reply;stream.next=null;reply=stream.next();assert.sameValue(reply.value,'2','chunk');assert.sameValue(reply.done,false);" = false := by kernel_rfl

theorem excluded_unknown : accepted "var s='2';var stream=unknown[Symbol.iterator]();var reply;reply=stream.next();assert.sameValue(reply.value,'2','chunk');assert.sameValue(reply.done,false);" = false := by kernel_rfl

theorem excluded_no_observations : accepted "var s='2';var stream=s[Symbol.iterator]();var reply;" = false := by kernel_rfl

theorem excluded_trailing : accepted "var s='2';var stream=s[Symbol.iterator]();var reply;reply=stream.next();assert.sameValue(reply.value,'2','chunk');assert.sameValue(reply.done,false);assert(false);" = false := by kernel_rfl

end JsProof.Test262.StringIteration.Boundary

#print axioms JsProof.Test262.StringIteration.Boundary.excluded_shadow
#print axioms JsProof.Test262.StringIteration.Boundary.excluded_alias
#print axioms JsProof.Test262.StringIteration.Boundary.excluded_member
#print axioms JsProof.Test262.StringIteration.Boundary.excluded_arguments
#print axioms JsProof.Test262.StringIteration.Boundary.excluded_wrong_read
#print axioms JsProof.Test262.StringIteration.Boundary.excluded_mutate
#print axioms JsProof.Test262.StringIteration.Boundary.excluded_unknown
#print axioms JsProof.Test262.StringIteration.Boundary.excluded_no_observations
#print axioms JsProof.Test262.StringIteration.Boundary.excluded_trailing
