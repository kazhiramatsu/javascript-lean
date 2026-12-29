import Test262DateDisplayInvalid
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateDisplayInvalid.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := DateDisplayInvalid.lexAll s | return false
  return (DateDisplayInvalid.parse ts).isSome

theorem excluded_locale : admitted r#"assert.sameValue(new Date(NaN).toLocaleString(), "Invalid Date", "invalid epoch");
"# = false := by kernel_rfl
theorem excluded_omitted : admitted r#"assert.sameValue(new Date().toTimeString(), "Invalid Date", "invalid epoch");
"# = false := by kernel_rfl
theorem excluded_parse : admitted r#"assert.sameValue(new Date('bad').toUTCString(), "Invalid Date", "invalid epoch");
"# = false := by kernel_rfl
theorem excluded_iso : admitted r#"assert.sameValue(new Date(Infinity).toISOString(), "Invalid Date", "invalid epoch");
"# = false := by kernel_rfl
theorem excluded_extra : admitted r#"assert.sameValue(new Date(NaN).toDateString(0), "Invalid Date", "invalid epoch");
"# = false := by kernel_rfl

#print axioms JsProof.Test262.DateDisplayInvalid.Boundary.excluded_locale
#print axioms JsProof.Test262.DateDisplayInvalid.Boundary.excluded_omitted
#print axioms JsProof.Test262.DateDisplayInvalid.Boundary.excluded_parse
#print axioms JsProof.Test262.DateDisplayInvalid.Boundary.excluded_iso
#print axioms JsProof.Test262.DateDisplayInvalid.Boundary.excluded_extra

end JsProof.Test262.DateDisplayInvalid.Boundary
