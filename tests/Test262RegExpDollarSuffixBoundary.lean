import Test262RegExpDollarSuffix
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpDollarSuffix.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := RegExpDollarSuffix.lexAll s | return false
  return (RegExpDollarSuffix.parse ts).isSome

theorem excluded_bad_arrow : admitted r#"let sample = new RegExp();
sample.exec = ()
=> ({ 0: "large", length: 1, index: 0 });
assert.sameValue("xy".replace(sample, "$'"), "");"# = false := by kernel_rfl
theorem excluded_wrong_count : admitted r#"let sample = new RegExp();
sample.exec = () => ({ 0: "large", length: 2, index: 0 });
assert.sameValue("xy".replace(sample, "$'"), "");"# = false := by kernel_rfl
theorem excluded_aliased : admitted r#"let sample = new RegExp();
s.exec = () => ({ 0: "large", length: 1, index: 0 });
assert.sameValue("xy".replace(sample, "$'"), "");"# = false := by kernel_rfl
theorem excluded_template : admitted r#"let sample = new RegExp();
sample.exec = () => ({ 0: "large", length: 1, index: 0 });
assert.sameValue("xy".replace(sample, "$<tag>"), "");"# = false := by kernel_rfl
theorem excluded_fake_end : admitted r#"let sample = new RegExp();
sample.exec = () => ({ 0: "large", length: 1, index: 0 });
assert.sameValue("xy".replace(x, "$'"), "");"# = false := by kernel_rfl
theorem excluded_unsafe : admitted r#"let sample = new RegExp();
sample.exec = () => ({ 0: "large", length: 1, index: 9007199254740992 });
assert.sameValue("xy".replace(sample, "$'"), "");"# = false := by kernel_rfl
theorem excluded_negative : admitted r#"let sample = new RegExp();
sample.exec = () => ({ 0: "large", length: 1, index: -1 });
assert.sameValue("xy".replace(sample, "$'"), "");"# = false := by kernel_rfl
theorem excluded_ctor : admitted r#"let sample = new RegExp(1);
sample.exec = () => ({ 0: "large", length: 1, index: 0 });
assert.sameValue("xy".replace(sample, "$'"), "");"# = false := by kernel_rfl
theorem excluded_reserved : admitted r#"let RegExp = new RegExp();
RegExp.exec = () => ({ 0: "large", length: 1, index: 0 });
assert.sameValue("xy".replace(RegExp, "$'"), "");"# = false := by kernel_rfl
theorem excluded_extra : admitted r#"let sample = new RegExp();
sample.exec = () => ({ 0: "large", length: 1, index: 0 });
assert.sameValue("xy".replace(sample, "$'"), "");sample.valueOf();"# = false := by kernel_rfl

#print axioms JsProof.Test262.RegExpDollarSuffix.Boundary.excluded_bad_arrow
#print axioms JsProof.Test262.RegExpDollarSuffix.Boundary.excluded_wrong_count
#print axioms JsProof.Test262.RegExpDollarSuffix.Boundary.excluded_aliased
#print axioms JsProof.Test262.RegExpDollarSuffix.Boundary.excluded_template
#print axioms JsProof.Test262.RegExpDollarSuffix.Boundary.excluded_fake_end
#print axioms JsProof.Test262.RegExpDollarSuffix.Boundary.excluded_unsafe
#print axioms JsProof.Test262.RegExpDollarSuffix.Boundary.excluded_negative
#print axioms JsProof.Test262.RegExpDollarSuffix.Boundary.excluded_ctor
#print axioms JsProof.Test262.RegExpDollarSuffix.Boundary.excluded_reserved
#print axioms JsProof.Test262.RegExpDollarSuffix.Boundary.excluded_extra

end JsProof.Test262.RegExpDollarSuffix.Boundary
