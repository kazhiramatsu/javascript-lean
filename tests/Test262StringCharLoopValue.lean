import Test262StringCharLoop
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringCharLoop.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem value_same : checked r#"for(var n=0;n<4;n++){if('lamp'.charAt(n)!=='lamp'.substring(n,n+1)){throw new Test262Error('position '+(n+3)+' read '+('lamp'.charAt(n)));}}"# = some true := by kernel_rfl

theorem value_wrap : checked r#"for(var n=-4;n<0;n++){if('a'.charAt(n)!=='b'.substring(n,n+1)){throw new Test262Error('position '+(n+3)+' read '+('a'.charAt(n)));}}"# = some true := by kernel_rfl

theorem value_outside : checked r#"for(var n=2;n<5;n++){if('x'.charAt(n)!=='yy'.substring(n,n+1)){throw new Test262Error('position '+(n+3)+' read '+('x'.charAt(n)));}}"# = some true := by kernel_rfl

theorem value_part : checked r#"for(var n=1;n<4;n++){if('blue'.charAt(n)!=='glue'.substring(n,n+1)){throw new Test262Error('position '+(n+3)+' read '+('blue'.charAt(n)));}}"# = some true := by kernel_rfl

theorem value_surrogate : checked r#"for(var n=0;n<1;n++){if('\ud83d\ude03'.charAt(n)!=='\ud83d\ude04'.substring(n,n+1)){throw new Test262Error('position '+(n+3)+' read '+('\ud83d\ude03'.charAt(n)));}}"# = some true := by kernel_rfl

theorem value_empty : checked r#"for(var n=-2;n<3;n++){if(''.charAt(n)!==''.substring(n,n+1)){throw new Test262Error('position '+(n+3)+' read '+(''.charAt(n)));}}"# = some true := by kernel_rfl

theorem value_edge : checked r#"for(var n=9007199254740990;n<9007199254740992;n++){if(''.charAt(n)!==''.substring(n,n+1)){throw new Test262Error('position '+(n+3)+' read '+(''.charAt(n)));}}"# = some true := by kernel_rfl

end JsProof.Test262.StringCharLoop.Controls

#print axioms JsProof.Test262.StringCharLoop.Controls.value_same
#print axioms JsProof.Test262.StringCharLoop.Controls.value_wrap
#print axioms JsProof.Test262.StringCharLoop.Controls.value_outside
#print axioms JsProof.Test262.StringCharLoop.Controls.value_part
#print axioms JsProof.Test262.StringCharLoop.Controls.value_surrogate
#print axioms JsProof.Test262.StringCharLoop.Controls.value_empty
#print axioms JsProof.Test262.StringCharLoop.Controls.value_edge
