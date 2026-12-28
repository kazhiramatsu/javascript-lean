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

theorem bad_index : checked r#"let hit=/k(k)/d.exec("kk");let spans=hit.indices;assert.sameValue(spans[1][0],0);"# = some false := by kernel_rfl

theorem bad_width : checked r#"let hit=/y(z)?/d.exec("yz");let spans=hit.indices;assert.sameValue(spans[1].length,3);"# = some false := by kernel_rfl

theorem bad_absent : checked r#"let hit=/(x?)/d.exec("foo");let spans=hit.indices;assert.sameValue(spans[1],undefined);"# = some false := by kernel_rfl

theorem bad_indices : checked r#"let hit=/k/.exec("_k");assert(hit.hasOwnProperty("indices"));"# = some false := by kernel_rfl

theorem bad_omitted : checked r#"let hit=/k/d.exec("_k");let spans=hit.indices;assert(!hit.hasOwnProperty("indices"));"# = some false := by kernel_rfl

theorem bad_type : checked r#"let hit=/y/d.exec("yy");let spans=hit.indices;assert.sameValue(typeof spans[0][1],"string");"# = some false := by kernel_rfl

end JsProof.Test262.RegExpIndexView.Controls

#print axioms JsProof.Test262.RegExpIndexView.Controls.bad_index
#print axioms JsProof.Test262.RegExpIndexView.Controls.bad_width
#print axioms JsProof.Test262.RegExpIndexView.Controls.bad_absent
#print axioms JsProof.Test262.RegExpIndexView.Controls.bad_indices
#print axioms JsProof.Test262.RegExpIndexView.Controls.bad_omitted
#print axioms JsProof.Test262.RegExpIndexView.Controls.bad_type
