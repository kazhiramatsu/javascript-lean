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

theorem wrong_close : checked r#"assert.throws(SyntaxError,function(){eval("/ab/;\n");});"# = some false := by kernel_rfl

theorem wrong_comment : checked r#"assert.throws(SyntaxError,function(){eval("//\n");});"# = some false := by kernel_rfl

theorem wrong_block : checked r#"assert.throws(SyntaxError,function(){eval("/*a\n*/");});"# = some false := by kernel_rfl

theorem wrong_text : checked r#"assert.throws(SyntaxError,function(){eval("/\\n/");});"# = some false := by kernel_rfl

theorem wrong_handler : checked r#"try { eval("/[\r]/").source; throw new Test262Error("found " + (eval("/[\r]/").source)); }
catch (caught) { if ((caught instanceof SyntaxError) !== false) { throw new Test262Error("unexpected " + (caught)); } }"# = some false := by kernel_rfl

theorem wrong_ls : checked r#"assert.throws(SyntaxError,function(){eval("/[x/]/;\u2028");});"# = some false := by kernel_rfl

end JsProof.Test262.RegExpLine.Controls

#print axioms JsProof.Test262.RegExpLine.Controls.wrong_close
#print axioms JsProof.Test262.RegExpLine.Controls.wrong_comment
#print axioms JsProof.Test262.RegExpLine.Controls.wrong_block
#print axioms JsProof.Test262.RegExpLine.Controls.wrong_text
#print axioms JsProof.Test262.RegExpLine.Controls.wrong_handler
#print axioms JsProof.Test262.RegExpLine.Controls.wrong_ls
