import Test262RegExpWordFallback
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpWordFallback.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem fallback_many : checked r#"function verify(item){RegExp.prototype.exec=item;var re=/\w/g;var str='.a1';assert.compareIterator(re[Symbol.matchAll](str),[matchValidator(['a'],1,str),matchValidator(['1'],2,str)]);}verify('plain');verify(12);verify(false);verify(Symbol());verify(null);"# = some true := by kernel_rfl

theorem fallback_non_global : checked r#"function verify(item){RegExp.prototype.exec=item;var re=/\w/;var str='.a1';assert.compareIterator(re[Symbol.matchAll](str),[matchValidator(['a'],1,str)]);}verify(undefined);"# = some true := by kernel_rfl

theorem fallback_symbols : checked r#"function verify(item){RegExp.prototype.exec=item;var re=/\w/g;var str='.a1';assert.compareIterator(re[Symbol.matchAll](str),[matchValidator(['a'],1,str),matchValidator(['1'],2,str)]);}verify(Symbol());verify(Symbol());"# = some true := by kernel_rfl

end JsProof.Test262.RegExpWordFallback.Controls

#print axioms JsProof.Test262.RegExpWordFallback.Controls.fallback_many
#print axioms JsProof.Test262.RegExpWordFallback.Controls.fallback_non_global
#print axioms JsProof.Test262.RegExpWordFallback.Controls.fallback_symbols
