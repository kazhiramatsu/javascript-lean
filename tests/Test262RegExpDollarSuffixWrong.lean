import Test262RegExpDollarSuffix
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpDollarSuffix.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpDollarSuffix.lexAll s | none
  let c ← RegExpDollarSuffix.parse ts
  return RegExpDollarSuffix.check c

theorem stale : checked r#"let sample = new RegExp();
sample.exec = () => ({ 0: "large", length: 1, index: 0 });
assert.sameValue("xy".replace(sample, "$'"), "");
sample.exec = () => ({ 0: "u", length: 1, index: 1 });
assert.sameValue("xy".replace(sample, "$'"), "");"# = some false := by kernel_rfl
theorem missing_copy : checked r#"let sample = new RegExp();
sample.exec = () => ({ 0: "ab", length: 1, index: 0 });
assert.sameValue("wxyz".replace(sample, "$'"), "yz");"# = some false := by kernel_rfl
theorem past_input : checked r#"let sample = new RegExp();
sample.exec = () => ({ 0: "f", length: 1, index: 7 });
assert.sameValue("va".replace(sample, "$'"), "");"# = some false := by kernel_rfl

#print axioms JsProof.Test262.RegExpDollarSuffix.Wrong.stale
#print axioms JsProof.Test262.RegExpDollarSuffix.Wrong.missing_copy
#print axioms JsProof.Test262.RegExpDollarSuffix.Wrong.past_input

end JsProof.Test262.RegExpDollarSuffix.Wrong
