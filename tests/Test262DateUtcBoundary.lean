import Test262DateUtc
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateUtc.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := DateUtc.lexAll s | return false
  return (DateUtc.parse ts).isSome

theorem excluded_non_number : admitted r#"assert.sameValue(Date.UTC(1970), undefined);
"# = false := by kernel_rfl
theorem excluded_local : admitted r#"var NaN = 0;
assert.sameValue(Date.UTC(NaN), NaN);
"# = false := by kernel_rfl
theorem excluded_text_year : admitted r#"assert.sameValue(Date.UTC('1970'), 0);
"# = false := by kernel_rfl
theorem excluded_object : admitted r#"assert.sameValue(Date.UTC({}), NaN);
"# = false := by kernel_rfl
theorem excluded_eighth : admitted r#"assert.sameValue(Date.UTC(1970,0,1,0,0,0,0,1), 0);
"# = false := by kernel_rfl
theorem excluded_hole : admitted r#"assert.sameValue(Date.UTC(1970,,1), 0);
"# = false := by kernel_rfl
theorem excluded_change : admitted r#"assert.sameValue(Date.UTC(1970), 0);
Date.UTC = null;
"# = false := by kernel_rfl

#print axioms JsProof.Test262.DateUtc.Boundary.excluded_non_number
#print axioms JsProof.Test262.DateUtc.Boundary.excluded_local
#print axioms JsProof.Test262.DateUtc.Boundary.excluded_text_year
#print axioms JsProof.Test262.DateUtc.Boundary.excluded_object
#print axioms JsProof.Test262.DateUtc.Boundary.excluded_eighth
#print axioms JsProof.Test262.DateUtc.Boundary.excluded_hole
#print axioms JsProof.Test262.DateUtc.Boundary.excluded_change

end JsProof.Test262.DateUtc.Boundary
