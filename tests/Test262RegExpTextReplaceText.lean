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

theorem text_arrow : checked r#"const sample = '𠀀a❤';
function rewrite(rx, sub) { return RegExp.prototype[Symbol.replace].call(rx, sample, sub); }
assert.sameValue(rewrite(/./gv, (piece, pos) => `<${piece}=${pos}>`), "<𠀀=0><a=2><❤=3>", "UTF-16");"# = some true := by kernel_rfl

theorem text_reverse : checked r#"const sample = '𠀀a❤';
function rewrite(rx, sub) { return RegExp.prototype[Symbol.replace].call(rx, sample, sub); }
assert.sameValue(rewrite(/[a❤]/gu, (p, i) => `${i}${p}`), "𠀀2a3❤");"# = some true := by kernel_rfl

theorem text_both : checked r#"const sample = '𠀀a❤';
function rewrite(rx, sub) { return RegExp.prototype[Symbol.replace].call(rx, sample, sub); }
assert.sameValue(rewrite(/\p{Script=Han}/v, '[$&]'), "[𠀀]a❤");
assert.sameValue(rewrite(/./gv, '$&$&'), "𠀀𠀀aa❤❤");"# = some true := by kernel_rfl

theorem text_ignored : checked r#"const sample = '𠀀a❤';
function rewrite(rx, sub) { return RegExp.prototype[Symbol.replace].call(rx, sample, sub); }
assert.sameValue(rewrite(/x/g, (piece, pos) => `<${piece}=${pos}>`), "𠀀a❤");
assert.sameValue(rewrite(/a/, '0'), "𠀀0❤");"# = some true := by kernel_rfl

end JsProof.Test262.RegExpTextReplace.Controls

#print axioms JsProof.Test262.RegExpTextReplace.Controls.text_arrow
#print axioms JsProof.Test262.RegExpTextReplace.Controls.text_reverse
#print axioms JsProof.Test262.RegExpTextReplace.Controls.text_both
#print axioms JsProof.Test262.RegExpTextReplace.Controls.text_ignored
