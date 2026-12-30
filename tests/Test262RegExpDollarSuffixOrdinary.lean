import Test262RegExpDollarSuffix
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpDollarSuffix.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpDollarSuffix.lexAll s | none
  let c ← RegExpDollarSuffix.parse ts
  return RegExpDollarSuffix.check c

theorem repeat_call : checked r#"let sample = new RegExp();
sample.exec = () => ({ 0: "large", length: 1, index: 0 });
assert.sameValue("xy".replace(sample, "$'"), "");
sample.exec = () => ({ 0: "n", length: 1, index: 4 });
assert.sameValue("XY".replace(sample, "$'"), "XY");
sample.exec = () => ({ 0: "QR", length: 1, index: 1 });
assert.sameValue("abc".replace(sample, "$'"), "a");
sample.exec = () => ({ 0: "r", length: 1, index: 1 });
assert.sameValue("abcdef".replace(sample, "$'"), "acdefcdef");
sample.exec = () => ({ 0: "", length: 1, index: 2 });
assert.sameValue("abcd".replace(sample, "$'"), "abcdcd");"# = some true := by kernel_rfl
theorem past_both : checked r#"let sample = new RegExp();
sample.exec = () => ({ 0: "large", length: 1, index: 0 });
assert.sameValue("xy".replace(sample, "$'"), "");"# = some true := by kernel_rfl
theorem interior : checked r#"let sample = new RegExp();
sample.exec = () => ({ 0: "r", length: 1, index: 1 });
assert.sameValue("abcdef".replace(sample, "$'"), "acdefcdef");"# = some true := by kernel_rfl
theorem empty_result : checked r#"let sample = new RegExp();
sample.exec = () => ({ 0: "", length: 1, index: 2 });
assert.sameValue("abcd".replace(sample, "$'"), "abcdcd");"# = some true := by kernel_rfl

#print axioms JsProof.Test262.RegExpDollarSuffix.Ordinary.repeat_call
#print axioms JsProof.Test262.RegExpDollarSuffix.Ordinary.past_both
#print axioms JsProof.Test262.RegExpDollarSuffix.Ordinary.interior
#print axioms JsProof.Test262.RegExpDollarSuffix.Ordinary.empty_result

end JsProof.Test262.RegExpDollarSuffix.Ordinary
