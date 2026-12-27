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

theorem bad_object : checked r#"var source = function(){return arguments;}(false,0n,'text'); assert.sameValue(String.prototype.trim.call(source),'[object Object]','custom type');"# = some false := by kernel_rfl

theorem bad_delimiter : checked r#"var source = new Error('broken'); assert.sameValue(String.prototype.trim.call(source),'Error broken','custom type');"# = some false := by kernel_rfl

theorem bad_empty : checked r#"var source = new Error('  '); assert.sameValue(String.prototype.trim.call(source),'Error','custom type');"# = some false := by kernel_rfl

end JsProof.Test262.StringTrimTypes.Controls

#print axioms JsProof.Test262.StringTrimTypes.Controls.bad_object
#print axioms JsProof.Test262.StringTrimTypes.Controls.bad_delimiter
#print axioms JsProof.Test262.StringTrimTypes.Controls.bad_empty
