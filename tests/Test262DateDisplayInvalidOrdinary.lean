import Test262DateDisplayInvalid
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateDisplayInvalid.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := DateDisplayInvalid.lexAll s | none
  let c ← DateDisplayInvalid.parse ts
  return DateDisplayInvalid.check c

theorem calendar : checked r#"assert.sameValue(new Date(undefined).toDateString(), "Invalid Date", "invalid epoch");
"# = some true := by kernel_rfl
theorem timestamp : checked r#"assert.sameValue(new Date(Infinity).toString(), "Invalid Date", "invalid epoch");
"# = some true := by kernel_rfl
theorem clock : checked r#"assert.sameValue(new Date(-Infinity).toTimeString(), "Invalid Date", "invalid epoch");
"# = some true := by kernel_rfl
theorem wide : checked r#"assert.sameValue(new Date(8640000000000001).toUTCString(), "Invalid Date", "invalid epoch");
"# = some true := by kernel_rfl

#print axioms JsProof.Test262.DateDisplayInvalid.Ordinary.calendar
#print axioms JsProof.Test262.DateDisplayInvalid.Ordinary.timestamp
#print axioms JsProof.Test262.DateDisplayInvalid.Ordinary.clock
#print axioms JsProof.Test262.DateDisplayInvalid.Ordinary.wide

end JsProof.Test262.DateDisplayInvalid.Ordinary
