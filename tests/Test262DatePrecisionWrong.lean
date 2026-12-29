import Test262DatePrecision
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DatePrecision.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := DatePrecision.lexAll s | none
  let c ← DatePrecision.parse ts
  return DatePrecision.check c

theorem reassociation : checked r#"assert.sameValue(Date.UTC(1970,0,1,100600000000,1,1,-362160000000000000), 60992);
"# = some false := by kernel_rfl
theorem exact_day : checked r#"assert.sameValue(Date.UTC(1970,0,200000000000,0,0,0,-17279999999913594880), 5120);
"# = some false := by kernel_rfl
theorem preserve_sign : checked r#"var stamp=new Date(-0); assert.sameValue(stamp.valueOf(), -0);
"# = some false := by kernel_rfl

#print axioms JsProof.Test262.DatePrecision.Wrong.reassociation
#print axioms JsProof.Test262.DatePrecision.Wrong.exact_day
#print axioms JsProof.Test262.DatePrecision.Wrong.preserve_sign

end JsProof.Test262.DatePrecision.Wrong
