import Test262RegExpLine
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpLine.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem edge_lf : checked r#"assert.throws(SyntaxError,function(){eval("/\n/");});"# = some true := by kernel_rfl

theorem edge_cr : checked r#"assert.throws(SyntaxError,function(){eval("/\\\r/");});"# = some true := by kernel_rfl

theorem edge_ls : checked r#"assert.throws(SyntaxError,function(){eval("/x\u2028/g");});"# = some true := by kernel_rfl

theorem edge_ps : checked r#"assert.throws(SyntaxError,function(){eval("/x\\\u2029/");});"# = some true := by kernel_rfl

theorem edge_comment : checked r#"assert.throws(SyntaxError,function(){eval("/x\\\n/g"); /* later 
 block */ });"# = some true := by kernel_rfl

theorem edge_class : checked r#"assert.throws(SyntaxError,function(){eval("/[xy/\n]/");});"# = some true := by kernel_rfl

theorem edge_escape : checked r#"assert.throws(SyntaxError,function(){eval("/[\\\n]/");});"# = some true := by kernel_rfl

end JsProof.Test262.RegExpLine.Controls

#print axioms JsProof.Test262.RegExpLine.Controls.edge_lf
#print axioms JsProof.Test262.RegExpLine.Controls.edge_cr
#print axioms JsProof.Test262.RegExpLine.Controls.edge_ls
#print axioms JsProof.Test262.RegExpLine.Controls.edge_ps
#print axioms JsProof.Test262.RegExpLine.Controls.edge_comment
#print axioms JsProof.Test262.RegExpLine.Controls.edge_class
#print axioms JsProof.Test262.RegExpLine.Controls.edge_escape
