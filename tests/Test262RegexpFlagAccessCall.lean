import Test262RegexpFlagAccess
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegexpFlagAccess.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem call_plain : checked r#"var capture=Object.getOwnPropertyDescriptor(RegExp.prototype,'dotAll').get;assert.throws(TypeError,function(){capture.call({});});"# = some true := by kernel_rfl

theorem call_args : checked r#"var capture=Object.getOwnPropertyDescriptor(RegExp.prototype,'dotAll').get;assert.throws(TypeError,function(){capture.call(arguments);});"# = some true := by kernel_rfl

theorem call_closure : checked r#"var capture=Object.getOwnPropertyDescriptor(RegExp.prototype,'dotAll').get;assert.throws(TypeError,function(){capture.call(()=>{});});"# = some true := by kernel_rfl

theorem call_big : checked r#"var capture=Object.getOwnPropertyDescriptor(RegExp.prototype,'dotAll').get;assert.throws(TypeError,function(){capture.call(24n);});"# = some true := by kernel_rfl

theorem call_symbol : checked r#"var capture=Object.getOwnPropertyDescriptor(RegExp.prototype,'dotAll').get;assert.throws(TypeError,function(){capture.call(Symbol('abc'));});"# = some true := by kernel_rfl

theorem call_saved : checked r#"var capture=Object.getOwnPropertyDescriptor(RegExp.prototype,'dotAll').get;var sig=Symbol();assert.throws(TypeError,function(){capture.call(sig);});"# = some true := by kernel_rfl

theorem call_nothing : checked r#"var capture=Object.getOwnPropertyDescriptor(RegExp.prototype,'dotAll').get;assert.sameValue(capture.call(RegExp.prototype),undefined);"# = some true := by kernel_rfl

theorem call_throws : checked r#"var capture=Object.getOwnPropertyDescriptor(RegExp.prototype,'dotAll').get;assert.throws(TypeError,function(){capture.call(RegExp.prototype);});"# = some false := by kernel_rfl

theorem call_boolean : checked r#"var capture=Object.getOwnPropertyDescriptor(RegExp.prototype,'dotAll').get;assert.sameValue(capture.call(RegExp.prototype),true);"# = some false := by kernel_rfl

end JsProof.Test262.RegexpFlagAccess.Controls

#print axioms JsProof.Test262.RegexpFlagAccess.Controls.call_plain
#print axioms JsProof.Test262.RegexpFlagAccess.Controls.call_args
#print axioms JsProof.Test262.RegexpFlagAccess.Controls.call_closure
#print axioms JsProof.Test262.RegexpFlagAccess.Controls.call_big
#print axioms JsProof.Test262.RegexpFlagAccess.Controls.call_symbol
#print axioms JsProof.Test262.RegexpFlagAccess.Controls.call_saved
#print axioms JsProof.Test262.RegexpFlagAccess.Controls.call_nothing
#print axioms JsProof.Test262.RegexpFlagAccess.Controls.call_throws
#print axioms JsProof.Test262.RegexpFlagAccess.Controls.call_boolean
