import Test262DateStatics
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateStatics.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := DateStatics.lexAll s | none
  let c ← DateStatics.parse ts
  return DateStatics.check c

theorem wrong_receiver : checked r#"assert(Date.hasOwnProperty("isPrototypeOf"));
"# = some false := by kernel_rfl
theorem wrong_arity : checked r#"assert.sameValue(Date.length, 3);
"# = some false := by kernel_rfl
theorem wrong_clock : checked r#"assert.sameValue(typeof Date.now(), "boolean");
"# = some false := by kernel_rfl

#print axioms JsProof.Test262.DateStatics.Wrong.wrong_receiver
#print axioms JsProof.Test262.DateStatics.Wrong.wrong_arity
#print axioms JsProof.Test262.DateStatics.Wrong.wrong_clock

end JsProof.Test262.DateStatics.Wrong
