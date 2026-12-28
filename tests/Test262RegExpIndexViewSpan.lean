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

theorem span_repeated : checked r#"let hit=/w(w)/d.exec("www");let spans=hit.indices;assert.sameValue(spans[1][0],1);assert.sameValue(spans[1][1],2);assert.sameValue(spans[0][0],0);"# = some true := by kernel_rfl

theorem span_empty : checked r#"let hit=/(x?)/d.exec("foo");let spans=hit.indices;assert.sameValue(spans[1][0],0);assert.sameValue(spans[1][1],0);"# = some true := by kernel_rfl

theorem span_omitted : checked r#"let hit=/(x?)?/d.exec("foo");let spans=hit.indices;assert.sameValue(spans[1],undefined);"# = some true := by kernel_rfl

theorem span_astral : checked r#"let text="🦊xqq";let hit=/x(q+)/d.exec(text);let spans=hit.indices;assert.sameValue(spans[1][0],3);assert.sameValue(spans[1][1],5);assert.sameValue(spans[0][0],2);"# = some true := by kernel_rfl

theorem span_backtrack : checked r#"let hit=/(hi|h)/d.exec("ah!");let spans=hit.indices;assert.sameValue(spans[1][0],1);assert.sameValue(spans[1][1],2);"# = some true := by kernel_rfl

end JsProof.Test262.RegExpIndexView.Controls

#print axioms JsProof.Test262.RegExpIndexView.Controls.span_repeated
#print axioms JsProof.Test262.RegExpIndexView.Controls.span_empty
#print axioms JsProof.Test262.RegExpIndexView.Controls.span_omitted
#print axioms JsProof.Test262.RegExpIndexView.Controls.span_astral
#print axioms JsProof.Test262.RegExpIndexView.Controls.span_backtrack
