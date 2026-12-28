import Test262RegExpTextReplace
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpTextReplace.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem wrong_index : checked r#"const sample = '𠀀a❤';
function rewrite(rx, sub) { return RegExp.prototype[Symbol.replace].call(rx, sample, sub); }
assert.sameValue(rewrite(/a/u, (piece, pos) => `<${piece}=${pos}>`), "𠀀<a=1>❤");"# = some false := by kernel_rfl

theorem wrong_order : checked r#"const sample = '𠀀a❤';
function rewrite(rx, sub) { return RegExp.prototype[Symbol.replace].call(rx, sample, sub); }
assert.sameValue(rewrite(/a/v, (p, i) => `${i}${p}`), "𠀀a2❤");"# = some false := by kernel_rfl

theorem wrong_suffix : checked r#"const sample = '𠀀a❤';
function rewrite(rx, sub) { return RegExp.prototype[Symbol.replace].call(rx, sample, sub); }
assert.sameValue(rewrite(/❤/g, '$$'), "𠀀a$$");"# = some false := by kernel_rfl

theorem wrong_all : checked r#"const sample = '𠀀a❤';
function rewrite(rx, sub) { return RegExp.prototype[Symbol.replace].call(rx, sample, sub); }
assert.sameValue(rewrite(/./v, '!'), "!!!");"# = some false := by kernel_rfl

end JsProof.Test262.RegExpTextReplace.Controls

#print axioms JsProof.Test262.RegExpTextReplace.Controls.wrong_index
#print axioms JsProof.Test262.RegExpTextReplace.Controls.wrong_order
#print axioms JsProof.Test262.RegExpTextReplace.Controls.wrong_suffix
#print axioms JsProof.Test262.RegExpTextReplace.Controls.wrong_all
