import Test262StringTrimTypes
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringTrimTypes.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem tags_args : checked r#"var source = function(){return arguments;}(false,0n,'text'); assert.sameValue(String.prototype.trim.call(source),'[object Arguments]','custom type');"# = some true := by kernel_rfl

theorem tags_empty : checked r#"var source = function(){return arguments}(); assert.sameValue(String.prototype.trim.call(source),'[object Arguments]','custom type');"# = some true := by kernel_rfl

theorem tags_error : checked r#"var source = new Error('  detail  '); assert.sameValue(String.prototype.trim.call(source),'Error:   detail','custom type');"# = some true := by kernel_rfl

theorem tags_unnamed : checked r#"var source = new Error(); assert.sameValue(String.prototype.trim.call(source),'Error','custom type');"# = some true := by kernel_rfl

theorem tags_blank : checked r#"var source = new Error(''); assert.sameValue(String.prototype.trim.call(source),'Error','custom type');"# = some true := by kernel_rfl

end JsProof.Test262.StringTrimTypes.Controls

#print axioms JsProof.Test262.StringTrimTypes.Controls.tags_args
#print axioms JsProof.Test262.StringTrimTypes.Controls.tags_empty
#print axioms JsProof.Test262.StringTrimTypes.Controls.tags_error
#print axioms JsProof.Test262.StringTrimTypes.Controls.tags_unnamed
#print axioms JsProof.Test262.StringTrimTypes.Controls.tags_blank
