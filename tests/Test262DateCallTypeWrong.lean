import Test262DateCallType
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateCallType.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := DateCallType.lexAll s | none
  let c ← DateCallType.parse ts
  return DateCallType.check c

theorem number : checked r#"assert.sameValue(typeof Date(Number.NaN), "number", "plain Date call");
"# = some false := by kernel_rfl
theorem last : checked r#"assert.sameValue(typeof Date(), "string", "plain Date call");
assert.sameValue(typeof Date(1, 2, 3), "string", "plain Date call");
assert.sameValue(typeof Date(undefined), "string", "plain Date call");
assert.sameValue(typeof Date(null), "string", "plain Date call");
assert.sameValue(typeof Date(Number.NaN), "string", "plain Date call");
assert.sameValue(typeof Date(Number.NEGATIVE_INFINITY), "string", "plain Date call");
assert.sameValue(typeof Date(Number.POSITIVE_INFINITY), "string", "plain Date call");
assert.sameValue(typeof Date(null), "object", "plain Date call");
"# = some false := by kernel_rfl

#print axioms JsProof.Test262.DateCallType.Wrong.number
#print axioms JsProof.Test262.DateCallType.Wrong.last

end JsProof.Test262.DateCallType.Wrong
