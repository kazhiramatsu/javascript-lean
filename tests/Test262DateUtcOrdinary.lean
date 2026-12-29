import Test262DateUtc
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateUtc.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := DateUtc.lexAll s | none
  let c ← DateUtc.parse ts
  return DateUtc.check c

theorem missing_vs_present : checked r#"assert.sameValue(Date.UTC(1970), 0);
assert.sameValue(Date.UTC(1970,undefined), NaN);
assert.sameValue(Date.UTC(), NaN);
"# = some true := by kernel_rfl
theorem decimal_zero : checked r#"assert.sameValue(Date.UTC(70.99, -0.75, 1.999, -0.25), 0);
assert.notSameValue(Date.UTC(1970, 0), -0);
"# = some true := by kernel_rfl
theorem carry : checked r#"assert.sameValue(Date.UTC(1968, 23, 32, 0, 1, -60), 0);
"# = some true := by kernel_rfl
theorem unbounded : checked r#"assert.sameValue(Date.UTC(2048,0,1,0,0,0,-Infinity), NaN);
"# = some true := by kernel_rfl

#print axioms JsProof.Test262.DateUtc.Ordinary.missing_vs_present
#print axioms JsProof.Test262.DateUtc.Ordinary.decimal_zero
#print axioms JsProof.Test262.DateUtc.Ordinary.carry
#print axioms JsProof.Test262.DateUtc.Ordinary.unbounded

end JsProof.Test262.DateUtc.Ordinary
