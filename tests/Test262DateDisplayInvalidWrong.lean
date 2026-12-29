import Test262DateDisplayInvalid
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateDisplayInvalid.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := DateDisplayInvalid.lexAll s | none
  let c ← DateDisplayInvalid.parse ts
  return DateDisplayInvalid.check c

theorem case_text : checked r#"assert.sameValue(new Date(undefined).toString(), "Invalid date", "invalid epoch");
"# = some false := by kernel_rfl
theorem finite_epoch : checked r#"assert.sameValue(new Date(0).toUTCString(), "Invalid Date", "invalid epoch");
"# = some false := by kernel_rfl

#print axioms JsProof.Test262.DateDisplayInvalid.Wrong.case_text
#print axioms JsProof.Test262.DateDisplayInvalid.Wrong.finite_epoch

end JsProof.Test262.DateDisplayInvalid.Wrong
