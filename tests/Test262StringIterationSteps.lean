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

theorem steps_ascii : checked r#"var s='2';var stream=s[Symbol.iterator]();var reply;reply=stream.next();assert.sameValue(reply.value,'2','chunk');assert.sameValue(reply.done,false);"# = some true := by kernel_rfl

theorem steps_empty : checked r#"var s='';var stream=s[Symbol.iterator]();var reply;reply=stream.next();assert.sameValue(reply.value,undefined,'chunk');assert.sameValue(reply.done,true);reply=stream.next();assert.sameValue(reply.value,undefined,'chunk');assert.sameValue(reply.done,true);"# = some true := by kernel_rfl

theorem steps_pair : checked r#"var lead='\uD800';var trail='\uDC00';var full=lead+trail;var s=full+trail+lead;var stream=s[Symbol.iterator]();var reply;reply=stream.next();assert.sameValue(reply.value,full,'chunk');assert.sameValue(reply.done,false);reply=stream.next();assert.sameValue(reply.value,trail,'chunk');assert.sameValue(reply.done,false);reply=stream.next();assert.sameValue(reply.value,lead,'chunk');assert.sameValue(reply.done,false);reply=stream.next();assert.sameValue(reply.value,undefined,'chunk');assert.sameValue(reply.done,true);"# = some true := by kernel_rfl

theorem steps_distinct : checked r#"var a='a';var s=a+'b';var stream=s[Symbol.iterator]();var reply;reply=stream.next();assert.sameValue(reply.value,a,'chunk');assert.sameValue(reply.done,false);reply=stream.next();assert.sameValue(reply.value,'b','chunk');assert.sameValue(reply.done,false);reply=stream.next();assert.sameValue(reply.value,undefined,'chunk');assert.sameValue(reply.done,true);"# = some true := by kernel_rfl

end JsProof.Test262.StringIteration.Controls

#print axioms JsProof.Test262.StringIteration.Controls.steps_ascii
#print axioms JsProof.Test262.StringIteration.Controls.steps_empty
#print axioms JsProof.Test262.StringIteration.Controls.steps_pair
#print axioms JsProof.Test262.StringIteration.Controls.steps_distinct
