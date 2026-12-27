import Test262StringReplace
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringReplace.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem template_unicode : checked r#"var word='été';var out;out=word.replaceAll('é','[$&]');assert.sameValue(out,'[é]t[é]');"# = some true := by kernel_rfl

theorem template_dollar : checked r#"assert.sameValue('k'.replaceAll('k','$$&$$$'),'$&$$');"# = some true := by kernel_rfl

theorem template_prefix : checked r#"assert.sameValue('aba'.replaceAll('a','$`'),'bab');"# = some true := by kernel_rfl

theorem template_suffix : checked r#"assert.sameValue('abcd'.replaceAll('b',"$'!"),'acd!cd');"# = some true := by kernel_rfl

theorem template_number : checked r#"assert.sameValue('b'.replaceAll('b','$1$29$0$01'),'$1$29$0$01');"# = some true := by kernel_rfl

theorem template_named : checked r#"assert.sameValue('b'.replace('b','$<x$&>'),'$<xb>');"# = some true := by kernel_rfl

theorem template_rescan : checked r#"assert.sameValue('a'.replace('a','$$&'),'a');"# = some false := by kernel_rfl

theorem template_origin : checked r#"assert.sameValue('aba'.replaceAll('a','$`'),'bb');"# = some false := by kernel_rfl

end JsProof.Test262.StringReplace.Controls

#print axioms JsProof.Test262.StringReplace.Controls.template_unicode
#print axioms JsProof.Test262.StringReplace.Controls.template_dollar
#print axioms JsProof.Test262.StringReplace.Controls.template_prefix
#print axioms JsProof.Test262.StringReplace.Controls.template_suffix
#print axioms JsProof.Test262.StringReplace.Controls.template_number
#print axioms JsProof.Test262.StringReplace.Controls.template_named
#print axioms JsProof.Test262.StringReplace.Controls.template_rescan
#print axioms JsProof.Test262.StringReplace.Controls.template_origin
