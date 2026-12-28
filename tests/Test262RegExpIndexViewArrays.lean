import Test262RegExpIndexView
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpIndexView.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem view_initial : checked r#"let hit=/[az]/d.exec("bbbbza");let spans=hit.indices;assert.sameValue(Object.getPrototypeOf(spans),Array.prototype);assert(Array.isArray(spans));assert(hit.hasOwnProperty("indices"));"# = some true := by kernel_rfl

theorem view_plain : checked r#"let hit=/z/.exec("zzz");assert(!hit.hasOwnProperty("indices"));"# = some true := by kernel_rfl

theorem view_unmatched : checked r#"let text="qzq";let hit=/q(p)?/d.exec(text);let spans=hit.indices;assert.sameValue(spans.length,hit.length);assert.sameValue(spans[1],undefined);"# = some true := by kernel_rfl

theorem view_pair : checked r#"let hit=/e(f)/d.exec("zef");let spans=hit.indices;assert.sameValue(Object.getPrototypeOf(spans[1]),Array.prototype);assert.sameValue(spans[1].length,2);assert.sameValue(typeof spans[1][0],"number");assert.sameValue(typeof spans[1][1],"number");"# = some true := by kernel_rfl

theorem view_first : checked r#"let hit=/(.)/d.exec("!z");let spans=hit.indices;assert(Array.isArray(spans[0]));assert(Array.isArray(spans[1]));assert.sameValue(spans[0].length,2);assert.sameValue(spans[1].length,2);"# = some true := by kernel_rfl

end JsProof.Test262.RegExpIndexView.Controls

#print axioms JsProof.Test262.RegExpIndexView.Controls.view_initial
#print axioms JsProof.Test262.RegExpIndexView.Controls.view_plain
#print axioms JsProof.Test262.RegExpIndexView.Controls.view_unmatched
#print axioms JsProof.Test262.RegExpIndexView.Controls.view_pair
#print axioms JsProof.Test262.RegExpIndexView.Controls.view_first
