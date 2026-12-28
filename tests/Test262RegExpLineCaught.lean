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

theorem caught_ls : checked r#"try { eval("/\u2028/").source; throw new Test262Error("found " + (eval("/\u2028/").source)); }
catch (caught) { if ((caught instanceof SyntaxError) !== true) { throw new Test262Error("unexpected " + (caught)); } }"# = some true := by kernel_rfl

theorem caught_crlf : checked r#"try { eval("/a\r\n/").source; throw new Test262Error("found " + (eval("/a\r\n/").source)); }
catch (caught) { if ((caught instanceof SyntaxError) !== true) { throw new Test262Error("unexpected " + (caught)); } }"# = some true := by kernel_rfl

theorem caught_escaped : checked r#"try { eval("/x\\\u000A/").source; throw new Test262Error("found " + (eval("/x\\\u000A/").source)); }
catch (caught) { if ((caught instanceof SyntaxError) !== true) { throw new Test262Error("unexpected " + (caught)); } }"# = some true := by kernel_rfl

theorem caught_slash : checked r#"try { eval("/a\\/\n/").source; throw new Test262Error("found " + (eval("/a\\/\n/").source)); }
catch (caught) { if ((caught instanceof SyntaxError) !== true) { throw new Test262Error("unexpected " + (caught)); } }"# = some true := by kernel_rfl

theorem caught_ps : checked r#"try { eval("/x\u2029/").source; throw new Test262Error("found " + (eval("/x\u2029/").source)); }
catch (caught) { if ((caught instanceof SyntaxError) !== true) { throw new Test262Error("unexpected " + (caught)); } }"# = some true := by kernel_rfl

end JsProof.Test262.RegExpLine.Controls

#print axioms JsProof.Test262.RegExpLine.Controls.caught_ls
#print axioms JsProof.Test262.RegExpLine.Controls.caught_crlf
#print axioms JsProof.Test262.RegExpLine.Controls.caught_escaped
#print axioms JsProof.Test262.RegExpLine.Controls.caught_slash
#print axioms JsProof.Test262.RegExpLine.Controls.caught_ps
