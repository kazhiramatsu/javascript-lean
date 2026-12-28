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

theorem name_first : checked r#"let pat="(?<tag>.)";for(let fl of [""]){let rx=new RegExp(pat,fl);assert.sameValue("[x]z","xz".replace(rx,"[$<tag>]"));}"# = some true := by kernel_rfl

theorem name_missing : checked r#"let pat="(?<head>m)";for(let fl of ["u"]){let rx=new RegExp(pat,fl);assert.sameValue("z","zm".replace(rx,"$<toString>$<absent>"));}"# = some true := by kernel_rfl

theorem name_unmatched : checked r#"let pat="(?<on>p)|(?<off>q)";for(let fl of ["g"]){let rx=new RegExp(pat,fl);assert.sameValue("q","qp".replace(rx,"$<off>"));}"# = some true := by kernel_rfl

theorem name_duplicate : checked r#"let pat="(?<k>b)|(?<k>a)";for(let fl of ["gu"]){let rx=new RegExp(pat,fl);assert.sameValue("a!b!a!","aba".replace(rx,"$<k>!"));}"# = some true := by kernel_rfl

theorem name_utf16 : checked r#"let pat="(?<ch>.)";for(let fl of ["gu"]){let rx=new RegExp(pat,fl);assert.sameValue("\ud834\udd1e!x!","\ud834\udd1ex".replaceAll(rx,"$<ch>!"));}"# = some true := by kernel_rfl

end JsProof.Test262.RegExpTemplate.Controls

#print axioms JsProof.Test262.RegExpTemplate.Controls.name_first
#print axioms JsProof.Test262.RegExpTemplate.Controls.name_missing
#print axioms JsProof.Test262.RegExpTemplate.Controls.name_unmatched
#print axioms JsProof.Test262.RegExpTemplate.Controls.name_duplicate
#print axioms JsProof.Test262.RegExpTemplate.Controls.name_utf16
