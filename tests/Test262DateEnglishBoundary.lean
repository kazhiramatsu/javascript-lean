import Test262DateEnglish
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateEnglish.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := DateEnglish.lexAll s | return false
  return (DateEnglish.parse ts).isSome

theorem excluded_other : admitted r#"assert.sameValue("Thu, 01 Jan 1970 00:00:00 GMT", (new Date("1970-01-01T00:00Z")).toString());
"# = false := by kernel_rfl
theorem excluded_not_called : admitted r#"assert.sameValue("Thu, 01 Jan 1970 00:00:00 GMT", (new Date("1970-01-01T00:00Z")).toUTCString);
"# = false := by kernel_rfl
theorem excluded_extra : admitted r#"assert.sameValue("Thu, 01 Jan 1970 00:00:00 GMT", (new Date("1970-01-01T00:00Z")).toUTCString());
calendar();
"# = false := by kernel_rfl
theorem excluded_bound : admitted r#"assert.sameValue("Thu, 01 Jan 1970 00:00:00 GMT", (new Altered("1970-01-01T00:00Z")).toUTCString());
"# = false := by kernel_rfl

#print axioms JsProof.Test262.DateEnglish.Boundary.excluded_other
#print axioms JsProof.Test262.DateEnglish.Boundary.excluded_not_called
#print axioms JsProof.Test262.DateEnglish.Boundary.excluded_extra
#print axioms JsProof.Test262.DateEnglish.Boundary.excluded_bound

end JsProof.Test262.DateEnglish.Boundary
