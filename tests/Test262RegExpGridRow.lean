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

theorem row_pair : checked r#"assert(!/\zx/.test("x"),"literal");
var rows = [["A","letter"],["Az","again"],];
for (var k=0; k<rows.length; k++) {
 var x=rows[k][0], y=rows[k][1];
 assert(/^p\A/.test("p"+x),"row "+y+" ok"); assert(new RegExp("p\\A").test("p"+x));
}"# = some true := by kernel_rfl

theorem row_cr : checked r#"var rows = [["\r","cr"]];
for (var k=0; k<rows.length; k++) {
 var x=rows[k][0], y=rows[k][1];
 assert(!new RegExp("\\Z").test("_"+x));
}"# = some true := by kernel_rfl

theorem row_text : checked r#"var rows = [["a","x"]];
for (var k=0; k<rows.length; k++) {
 var x=rows[k][0], y=rows[k][1];
 assert(/aa/.test("" + x + "a"));
}"# = some true := by kernel_rfl

theorem row_zero : checked r#"var rows = [["x","x"], ["",""]];
for (var k=0; k<rows.length; k++) {
 var x=rows[k][0], y=rows[k][1];
 assert(!/q/.test("b"+y));
}"# = some true := by kernel_rfl

theorem row_anchor : checked r#"assert(new RegExp("^\\Z$").test("Z"));var rows = [["\n","n"]];
for (var k=0; k<rows.length; k++) {
 var x=rows[k][0], y=rows[k][1];
 assert(!/x$/.test("x"+x));
}"# = some true := by kernel_rfl

end JsProof.Test262.RegExpGrid.Controls

#print axioms JsProof.Test262.RegExpGrid.Controls.row_pair
#print axioms JsProof.Test262.RegExpGrid.Controls.row_cr
#print axioms JsProof.Test262.RegExpGrid.Controls.row_text
#print axioms JsProof.Test262.RegExpGrid.Controls.row_zero
#print axioms JsProof.Test262.RegExpGrid.Controls.row_anchor
