import Test262RegExpTemplate
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpTemplate.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem bad_group : checked r#"let pat="(?<id>.)";for(let fl of ["g"]){let rx=new RegExp(pat,fl);assert.sameValue("vu","uv".replace(rx,"$<id>"));}"# = some false := by kernel_rfl

theorem bad_duplicate : checked r#"let pat="(?<k>a)|(?<k>b)";for(let fl of [""]){let rx=new RegExp(pat,fl);assert.sameValue("[]b","ab".replace(rx,"[$<k>]"));}"# = some false := by kernel_rfl

theorem bad_own : checked r#"let pat="(?<id>x)";for(let fl of [""]){let rx=new RegExp(pat,fl);assert.sameValue("xa","xa".replace(rx,"$<constructor>"));}"# = some false := by kernel_rfl

theorem bad_capture : checked r#"let pat="(.)";for(let fl of [""]){let rx=new RegExp(pat,fl);assert.sameValue("","x".replace(rx,"$<x>"));}"# = some false := by kernel_rfl

theorem bad_unclosed : checked r#"let pat="(?<a>.)";for(let fl of [""]){let rx=new RegExp(pat,fl);assert.sameValue("a","a".replace(rx,"$<a"));}"# = some false := by kernel_rfl

theorem bad_unit : checked r#"let pat="(?<t>.)";for(let fl of ["g"]){let rx=new RegExp(pat,fl);assert.sameValue("x","\ud834\udd1e".replace(rx,"x"));}"# = some false := by kernel_rfl

end JsProof.Test262.RegExpTemplate.Controls

#print axioms JsProof.Test262.RegExpTemplate.Controls.bad_group
#print axioms JsProof.Test262.RegExpTemplate.Controls.bad_duplicate
#print axioms JsProof.Test262.RegExpTemplate.Controls.bad_own
#print axioms JsProof.Test262.RegExpTemplate.Controls.bad_capture
#print axioms JsProof.Test262.RegExpTemplate.Controls.bad_unclosed
#print axioms JsProof.Test262.RegExpTemplate.Controls.bad_unit
