import Test262StringIteration
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringIteration.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem bad_split : checked r#"var s='\uD800\uDFFF';var stream=s[Symbol.iterator]();var reply;reply=stream.next();assert.sameValue(reply.value,'\uD800','chunk');assert.sameValue(reply.done,false);"# = some false := by kernel_rfl

theorem bad_trail : checked r#"var s='\uDFFF';var stream=s[Symbol.iterator]();var reply;reply=stream.next();assert.sameValue(reply.value,'\uFFFD','chunk');assert.sameValue(reply.done,false);"# = some false := by kernel_rfl

theorem bad_empty : checked r#"var s='';var stream=s[Symbol.iterator]();var reply;reply=stream.next();assert.sameValue(reply.value,'','chunk');assert.sameValue(reply.done,true);"# = some false := by kernel_rfl

theorem bad_exhausted : checked r#"var s='';var stream=s[Symbol.iterator]();var reply;reply=stream.next();assert.sameValue(reply.value,undefined,'chunk');assert.sameValue(reply.done,true);reply=stream.next();assert.sameValue(reply.value,undefined,'chunk');assert.sameValue(reply.done,false);"# = some false := by kernel_rfl

theorem bad_order : checked r#"var s='xy';var stream=s[Symbol.iterator]();var reply;reply=stream.next();assert.sameValue(reply.value,'y','chunk');assert.sameValue(reply.done,false);"# = some false := by kernel_rfl

end JsProof.Test262.StringIteration.Controls

#print axioms JsProof.Test262.StringIteration.Controls.bad_split
#print axioms JsProof.Test262.StringIteration.Controls.bad_trail
#print axioms JsProof.Test262.StringIteration.Controls.bad_empty
#print axioms JsProof.Test262.StringIteration.Controls.bad_exhausted
#print axioms JsProof.Test262.StringIteration.Controls.bad_order
