import Test262RegExpGrid
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpGrid.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem wrong_later : checked r#"assert(!/\zx/.test("x"),"literal");
var rows = [["A","letter"],["za","again"],];
for (var k=0; k<rows.length; k++) {
 var x=rows[k][0], y=rows[k][1];
 assert(/^p\A/.test("p"+x),"row "+y+" ok"); assert(new RegExp("p\\A").test("p"+x));
}"# = some false := by kernel_rfl

theorem wrong_early : checked r#"assert(/\zx/.test("x"),"literal");
var rows = [["A","letter"],["Az","again"],];
for (var k=0; k<rows.length; k++) {
 var x=rows[k][0], y=rows[k][1];
 assert(/^p\A/.test("p"+x),"row "+y+" ok"); assert(new RegExp("p\\A").test("p"+x));
}"# = some false := by kernel_rfl

theorem wrong_column : checked r#"assert(!/\zx/.test("x"),"literal");
var rows = [["A","letter"],["Az","again"],];
for (var k=0; k<rows.length; k++) {
 var x=rows[k][0], y=rows[k][1];
 assert(/^p\A/.test("p"+y),"row "+y+" ok"); assert(new RegExp("p\\A").test("p"+x));
}"# = some false := by kernel_rfl

theorem wrong_identity : checked r#"var rows = [["\r","cr"]];
for (var k=0; k<rows.length; k++) {
 var x=rows[k][0], y=rows[k][1];
 assert(new RegExp("\\Z").test("_"+x));
}"# = some false := by kernel_rfl

end JsProof.Test262.RegExpGrid.Controls

#print axioms JsProof.Test262.RegExpGrid.Controls.wrong_later
#print axioms JsProof.Test262.RegExpGrid.Controls.wrong_early
#print axioms JsProof.Test262.RegExpGrid.Controls.wrong_column
#print axioms JsProof.Test262.RegExpGrid.Controls.wrong_identity
