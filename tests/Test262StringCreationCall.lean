import Test262StringCreation
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringCreation.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem call_symbols : checked r#"assert.sameValue(String(Symbol('x')),'Symbol(x)'); assert.throws(TypeError,function(){new String(Symbol('x'));}); assert.sameValue(String(Symbol(undefined)),'Symbol()');"# = some true := by kernel_rfl

theorem call_empty : checked r#"assert.sameValue(String(),''); assert.sameValue(String(eval()),'undefined'); assert.sameValue(String(function(){}()),'undefined');"# = some true := by kernel_rfl

theorem call_array : checked r#"var sample=String(function(){return [2,3,'ok']}()); if(sample!=='2,3,ok'){throw new Test262Error('parts');}"# = some true := by kernel_rfl

theorem call_sparse : checked r#"assert.sameValue(String(new Array(1)),'');"# = some true := by kernel_rfl

theorem call_plain : checked r#"assert.sameValue(String({}),'[object '+'Object'+']');"# = some true := by kernel_rfl

theorem call_nan : checked r#"assert.sameValue(String(NaN),'0');"# = some false := by kernel_rfl

theorem call_wrong : checked r#"assert.throws(TypeError,function(){String(Symbol('hello'));});"# = some false := by kernel_rfl

theorem call_ignored : checked r#"assert.sameValue(String(Symbol()),'Symbol(undefined)');"# = some false := by kernel_rfl

theorem call_length : checked r#"assert.sameValue(String(new Array(1)),'1');"# = some false := by kernel_rfl

theorem call_large : checked r#"assert.sameValue(String(1000000000000000000000),'1e+21');"# = some true := by kernel_rfl

end JsProof.Test262.StringCreation.Controls

#print axioms JsProof.Test262.StringCreation.Controls.call_symbols
#print axioms JsProof.Test262.StringCreation.Controls.call_empty
#print axioms JsProof.Test262.StringCreation.Controls.call_array
#print axioms JsProof.Test262.StringCreation.Controls.call_sparse
#print axioms JsProof.Test262.StringCreation.Controls.call_plain
#print axioms JsProof.Test262.StringCreation.Controls.call_nan
#print axioms JsProof.Test262.StringCreation.Controls.call_wrong
#print axioms JsProof.Test262.StringCreation.Controls.call_ignored
#print axioms JsProof.Test262.StringCreation.Controls.call_length
#print axioms JsProof.Test262.StringCreation.Controls.call_large
