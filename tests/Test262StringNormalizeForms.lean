import Test262StringNormalize
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringNormalize.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem forms_omitted : checked r#"assert.sameValue('A\u0301'.normalize(),'Á');"# = some true := by kernel_rfl

theorem forms_undefined : checked r#"assert.sameValue('A\u0301'.normalize(undefined),'Á');"# = some true := by kernel_rfl

theorem forms_nfd : checked r#"assert.sameValue('\u212B'.normalize('NFD'),'A\u030A');"# = some true := by kernel_rfl

theorem forms_nfkc : checked r#"assert.sameValue('\uFF21\u0301'.normalize('NFKC'),'Á');"# = some true := by kernel_rfl

theorem forms_nfkd : checked r#"assert.sameValue('ﬂ'.normalize('NFKD'),'fl');"# = some true := by kernel_rfl

theorem forms_wrong : checked r#"assert.sameValue('ﬂ'.normalize('NFD'),'fl');"# = some false := by kernel_rfl

theorem forms_forbidden : checked r#"assert.sameValue('\u0340'.normalize('NFC'),'\u0340');"# = some false := by kernel_rfl

theorem forms_blocked : checked r#"assert.sameValue('A\u0305\u0301'.normalize(),'\u00c1\u0305');"# = some false := by kernel_rfl

end JsProof.Test262.StringNormalize.Controls

#print axioms JsProof.Test262.StringNormalize.Controls.forms_omitted
#print axioms JsProof.Test262.StringNormalize.Controls.forms_undefined
#print axioms JsProof.Test262.StringNormalize.Controls.forms_nfd
#print axioms JsProof.Test262.StringNormalize.Controls.forms_nfkc
#print axioms JsProof.Test262.StringNormalize.Controls.forms_nfkd
#print axioms JsProof.Test262.StringNormalize.Controls.forms_wrong
#print axioms JsProof.Test262.StringNormalize.Controls.forms_forbidden
#print axioms JsProof.Test262.StringNormalize.Controls.forms_blocked
