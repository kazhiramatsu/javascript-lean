import Test262DateCallType
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateCallType.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := DateCallType.lexAll s | none
  let c ← DateCallType.parse ts
  return DateCallType.check c

theorem calls : checked r#"assert.sameValue(typeof Date(), "string", "plain Date call");
assert.sameValue(typeof Date(1, 2, 3), "string", "plain Date call");
assert.sameValue(typeof Date(undefined), "string", "plain Date call");
assert.sameValue(typeof Date(null), "string", "plain Date call");
assert.sameValue(typeof Date(Number.NaN), "string", "plain Date call");
assert.sameValue(typeof Date(Number.NEGATIVE_INFINITY), "string", "plain Date call");
assert.sameValue(typeof Date(Number.POSITIVE_INFINITY), "string", "plain Date call");
"# = some true := by kernel_rfl
theorem numbers : checked r#"assert.sameValue(typeof Date(3, 1, 2, 4, 5, 6, 7, 8), "string", "plain Date call");
"# = some true := by kernel_rfl

#print axioms JsProof.Test262.DateCallType.Ordinary.calls
#print axioms JsProof.Test262.DateCallType.Ordinary.numbers

end JsProof.Test262.DateCallType.Ordinary
