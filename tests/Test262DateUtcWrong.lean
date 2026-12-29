import Test262DateUtc
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateUtc.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := DateUtc.lexAll s | none
  let c ← DateUtc.parse ts
  return DateUtc.check c

theorem negative_zero : checked r#"assert.sameValue(Date.UTC(70), -0);
"# = some false := by kernel_rfl
theorem no_default : checked r#"assert.sameValue(Date.UTC(1970,undefined), 0);
"# = some false := by kernel_rfl
theorem wrong_date : checked r#"assert.sameValue(Date.UTC(2000,12), NaN);
"# = some false := by kernel_rfl

#print axioms JsProof.Test262.DateUtc.Wrong.negative_zero
#print axioms JsProof.Test262.DateUtc.Wrong.no_default
#print axioms JsProof.Test262.DateUtc.Wrong.wrong_date

end JsProof.Test262.DateUtc.Wrong
