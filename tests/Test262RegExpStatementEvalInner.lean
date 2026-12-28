import Test262RegExpStatementEval
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpStatementEval.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem inner_label : checked r#"var out = eval('{key:91}/x/g;');
var sample = 2;"# = some true := by kernel_rfl

theorem inner_empty : checked r#"var out = eval('{}/item/;');
var sample = 37;"# = some true := by kernel_rfl

theorem inner_semi : checked r#"var out = eval('{set:9;}/u/y;');
var sample = 0;"# = some true := by kernel_rfl

theorem inner_comment : checked r#"var out = eval('/*before*/ {tag:8} /*word*/ /f/im;');
var sample = 37;"# = some true := by kernel_rfl

theorem inner_cr : checked r#"var out = eval('{}\r\n/_2/ms;');
var sample = 37;"# = some true := by kernel_rfl

theorem inner_reused : checked r#"var out = eval('{out:5}/out/g;');
var sample = 5;"# = some true := by kernel_rfl

end JsProof.Test262.RegExpStatementEval.Controls

#print axioms JsProof.Test262.RegExpStatementEval.Controls.inner_label
#print axioms JsProof.Test262.RegExpStatementEval.Controls.inner_empty
#print axioms JsProof.Test262.RegExpStatementEval.Controls.inner_semi
#print axioms JsProof.Test262.RegExpStatementEval.Controls.inner_comment
#print axioms JsProof.Test262.RegExpStatementEval.Controls.inner_cr
#print axioms JsProof.Test262.RegExpStatementEval.Controls.inner_reused
