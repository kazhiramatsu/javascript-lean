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

theorem errors_inside : checked r#"for(var n=0;n<4;n++){if('rate'.charAt(n)!=='rare'.substring(n,n+1)){throw new Test262Error('position '+(n+3)+' read '+('rate'.charAt(n)));}}"# = some false := by kernel_rfl

theorem errors_pair : checked r#"for(var n=0;n<2;n++){if('\ud83d\ude03'.charAt(n)!=='\ud83d\ude04'.substring(n,n+1)){throw new Test262Error('position '+(n+3)+' read '+('\ud83d\ude03'.charAt(n)));}}"# = some false := by kernel_rfl

theorem errors_size : checked r#"for(var n=0;n<1;n++){if('x'.charAt(n)!==''.substring(n,n+1)){throw new Test262Error('position '+(n+3)+' read '+('x'.charAt(n)));}}"# = some false := by kernel_rfl

theorem errors_signed : checked r#"for(var n=-3;n<1;n++){if('A'.charAt(n)!=='a'.substring(n,n+1)){throw new Test262Error('position '+(n+3)+' read '+('A'.charAt(n)));}}"# = some false := by kernel_rfl

end JsProof.Test262.StringCharLoop.Controls

#print axioms JsProof.Test262.StringCharLoop.Controls.errors_inside
#print axioms JsProof.Test262.StringCharLoop.Controls.errors_pair
#print axioms JsProof.Test262.StringCharLoop.Controls.errors_size
#print axioms JsProof.Test262.StringCharLoop.Controls.errors_signed
