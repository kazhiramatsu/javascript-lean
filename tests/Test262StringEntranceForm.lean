import Test262StringEntrance
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringEntrance.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem form_symbol : checked r#"var token=Symbol('x');assert.throws(TypeError,function(){'abc'.normalize(token);});"# = some true := by kernel_rfl

theorem form_throw : checked r#"var v={toString:function(){throw new Test262Error();}};assert.throws(Test262Error,function(){'abc'.normalize(v);});"# = some true := by kernel_rfl

theorem form_range : checked r#"assert.throws(RangeError,function(){'abc'.normalize('nfc');});assert.throws(RangeError,function(){'abc'.normalize('NfC');});assert.throws(RangeError,function(){'abc'.normalize(null);});"# = some true := by kernel_rfl

theorem form_return : checked r#"assert.throws(RangeError,function(){'abc'.normalize({toString(){return 'NFFC';}});});"# = some true := by kernel_rfl

theorem form_precedence : checked r#"var v={toString:function(){throw new Test262Error();}};assert.throws(Test262Error,function(){String.prototype.normalize.call(v,Symbol());});"# = some true := by kernel_rfl

theorem form_wrong : checked r#"assert.throws(RangeError,function(){'abc'.normalize('NFC');});"# = some false := by kernel_rfl

theorem form_default : checked r#"assert.throws(RangeError,function(){'abc'.normalize(undefined);});"# = some false := by kernel_rfl

theorem form_mismatch : checked r#"assert.throws(TypeError,function(){'abc'.normalize(null);});"# = some false := by kernel_rfl

end JsProof.Test262.StringEntrance.Controls

#print axioms JsProof.Test262.StringEntrance.Controls.form_symbol
#print axioms JsProof.Test262.StringEntrance.Controls.form_throw
#print axioms JsProof.Test262.StringEntrance.Controls.form_range
#print axioms JsProof.Test262.StringEntrance.Controls.form_return
#print axioms JsProof.Test262.StringEntrance.Controls.form_precedence
#print axioms JsProof.Test262.StringEntrance.Controls.form_wrong
#print axioms JsProof.Test262.StringEntrance.Controls.form_default
#print axioms JsProof.Test262.StringEntrance.Controls.form_mismatch
