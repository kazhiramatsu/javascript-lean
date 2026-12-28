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

theorem row_nested : checked r#"let pat="(?<a>.)";for(let fl of [""]){let rx=new RegExp(pat,fl);assert.sameValue("a","ya".replace(rx,"$<$1>"));}"# = some true := by kernel_rfl

theorem row_plain : checked r#"let pat="(.)";for(let fl of ["u"]){let rx=new RegExp(pat,fl);assert.sameValue("$<y>a","ya".replace(rx,"$<$1>"));}"# = some true := by kernel_rfl

theorem row_dollar : checked r#"let pat="(?<a>.)";for(let fl of [""]){let rx=new RegExp(pat,fl);assert.sameValue("$<a>a","ya".replace(rx,"$$<a>"));}"# = some true := by kernel_rfl

theorem row_unclosed : checked r#"let pat="(?<a>.)";for(let fl of [""]){let rx=new RegExp(pat,fl);assert.sameValue("$<xyb","yb".replace(rx,"$<x$1"));}"# = some true := by kernel_rfl

theorem row_reuse : checked r#"let pat="(?<a>.)(?<b>.)";for(let fl of ["g","ug"]){let rx=new RegExp(pat,fl);assert.sameValue("badc","abcd".replace(rx,"$<b>$<a>"));assert.sameValue("21","12".replaceAll(rx,"$2$1"));}"# = some true := by kernel_rfl

end JsProof.Test262.RegExpTemplate.Controls

#print axioms JsProof.Test262.RegExpTemplate.Controls.row_nested
#print axioms JsProof.Test262.RegExpTemplate.Controls.row_plain
#print axioms JsProof.Test262.RegExpTemplate.Controls.row_dollar
#print axioms JsProof.Test262.RegExpTemplate.Controls.row_unclosed
#print axioms JsProof.Test262.RegExpTemplate.Controls.row_reuse
