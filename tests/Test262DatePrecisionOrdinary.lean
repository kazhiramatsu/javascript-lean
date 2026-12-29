import Test262DatePrecision
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DatePrecision.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := DatePrecision.lexAll s | none
  let c ← DatePrecision.parse ts
  return DatePrecision.check c

theorem two_roundings : checked r#"assert.sameValue(Date.UTC(1970,0,1,100600000000,1,1,-362160000000000000), 61056);
assert.sameValue(Date.UTC(1970,0,200000000000,0,0,0,-17279999999913594880), 4096);
"# = some true := by kernel_rfl
theorem single_zero : checked r#"var stamp=new Date(-0); assert.notSameValue(stamp.valueOf(), -0);
"# = some true := by kernel_rfl
theorem distant : checked r#"const when=new Date(1998,1,200000000001); assert.sameValue(when.getTime(), NaN); assert.sameValue(when.valueOf(), NaN);
"# = some true := by kernel_rfl

#print axioms JsProof.Test262.DatePrecision.Ordinary.two_roundings
#print axioms JsProof.Test262.DatePrecision.Ordinary.single_zero
#print axioms JsProof.Test262.DatePrecision.Ordinary.distant

end JsProof.Test262.DatePrecision.Ordinary
