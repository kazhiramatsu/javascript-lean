import Test262RegExpReplacementRendering
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpReplacementRendering.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem search_order : checked r#"var result;
var searchValue;
searchValue = /./iyg;
Object.defineProperty(searchValue, Symbol.replace, {value: undefined});
result = 'A /./giy B /./iyg'.replaceAll(searchValue, 'x');
assert.sameValue(result, 'A x B /./iyg', 'canonical order');"# = some true := by kernel_rfl

theorem search_both : checked r#"var result;
var searchValue;
searchValue = /./iyg;
Object.defineProperty(searchValue, Symbol.replace, {value: undefined});
result = '/./giy/./giy'.replaceAll(searchValue, 'x');
assert.sameValue(result, 'xx', 'canonical order');"# = some true := by kernel_rfl

end JsProof.Test262.RegExpReplacementRendering.Controls

#print axioms JsProof.Test262.RegExpReplacementRendering.Controls.search_order
#print axioms JsProof.Test262.RegExpReplacementRendering.Controls.search_both
