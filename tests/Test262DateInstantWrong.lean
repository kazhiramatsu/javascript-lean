import Test262DateInstant
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateInstant.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := DateInstant.lexAll s | none
  let c ← DateInstant.parse ts
  return DateInstant.check c

theorem misread : checked r#"assert.sameValue(new Date(-3).toTemporalInstant().epochNanoseconds, -3000n, "epoch");
"# = some false := by kernel_rfl
theorem not_type : checked r#"var clock = new Date(NaN);
assert.throws(TypeError, function(){clock.toTemporalInstant();}, "invalid");
"# = some false := by kernel_rfl

#print axioms JsProof.Test262.DateInstant.Wrong.misread
#print axioms JsProof.Test262.DateInstant.Wrong.not_type

end JsProof.Test262.DateInstant.Wrong
