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

theorem coercion_array : checked r#"var x='é';assert.sameValue(x.normalize(['NFD']),'e\u0301','array');"# = some true := by kernel_rfl

theorem coercion_boxed : checked r#"var x=new String('é');assert.sameValue(x.normalize(new String('NFD')),'e\u0301');"# = some true := by kernel_rfl

theorem coercion_object : checked r#"var form={toString:function(){return 'NFKD';}};assert.sameValue('ﬀ'.normalize(form),'ff');"# = some true := by kernel_rfl

theorem coercion_previous : checked r#"var f={toString:function(){return 'NFD';}};var old=f;f={toString:function(){return 'NFC';}};var x='é';assert.sameValue(x.normalize(old),'e\u0301');assert.sameValue(x.normalize(f),x);"# = some true := by kernel_rfl

theorem coercion_wrong : checked r#"var form='NFD';form='NFC';assert.sameValue('é'.normalize(form),'e\u0301');"# = some false := by kernel_rfl

theorem coercion_second : checked r#"var want='e\u0301';assert.sameValue('é'.normalize('NFD'),want);want='x';assert.sameValue('é'.normalize('NFD'),want);"# = some false := by kernel_rfl

end JsProof.Test262.StringNormalize.Controls

#print axioms JsProof.Test262.StringNormalize.Controls.coercion_array
#print axioms JsProof.Test262.StringNormalize.Controls.coercion_boxed
#print axioms JsProof.Test262.StringNormalize.Controls.coercion_object
#print axioms JsProof.Test262.StringNormalize.Controls.coercion_previous
#print axioms JsProof.Test262.StringNormalize.Controls.coercion_wrong
#print axioms JsProof.Test262.StringNormalize.Controls.coercion_second
