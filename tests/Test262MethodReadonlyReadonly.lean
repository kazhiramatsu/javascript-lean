import Test262MethodReadonly
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.MethodReadonly.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem readonly_function : checked r#"if (!(String.prototype.charCodeAt.hasOwnProperty('length'))) { throw new Test262Error('unexpected' + String.prototype.charCodeAt.hasOwnProperty('length')); }var old=String.prototype.charCodeAt.length; verifyNotWritable(String.prototype.charCodeAt, 'length', null, function(){return 'fresh';});if (String.prototype.charCodeAt.length !== old) { throw new Test262Error('unexpected' + String.prototype.charCodeAt.length); }"# = some true := by kernel_rfl

theorem readonly_map : checked r#"assert(!!Array.prototype.map.hasOwnProperty('length'));var old=Array.prototype.map.length; verifyNotWritable(Array.prototype.map, 'length', null, function(){return 'fresh';});assert.sameValue(Array.prototype.map.length,old,'required');"# = some true := by kernel_rfl

theorem readonly_exec : checked r#"assert.sameValue(RegExp.prototype.exec.hasOwnProperty('length'),true,'required');var old=RegExp.prototype.exec.length; verifyNotWritable(RegExp.prototype.exec, 'length', null, function(){return 'fresh';});assert.sameValue(RegExp.prototype.exec.length,old,'required');"# = some true := by kernel_rfl

theorem readonly_length : checked r#"if (!(Object.prototype.valueOf.hasOwnProperty('length'))) { throw new Test262Error('unexpected' + Object.prototype.valueOf.hasOwnProperty('length')); }var old=Object.prototype.valueOf.length; verifyNotWritable(Object.prototype.valueOf, 'length', null, function(){return 'fresh';});if (Object.prototype.valueOf.length !== 0) { throw new Test262Error('unexpected' + Object.prototype.valueOf.length); }"# = some true := by kernel_rfl

theorem readonly_bad : checked r#"if (!(String.prototype.substring.hasOwnProperty('length'))) { throw new Test262Error('unexpected' + String.prototype.substring.hasOwnProperty('length')); }var old=String.prototype.substring.length; verifyNotWritable(String.prototype.substring, 'length', null, function(){return 'fresh';});if (String.prototype.substring.length !== 1) { throw new Test262Error('unexpected' + String.prototype.substring.length); }"# = some false := by kernel_rfl

theorem readonly_wrong_zero : checked r#"assert.sameValue(Math.abs.hasOwnProperty('length'),true,'required');var old=Math.abs.length; verifyNotWritable(Math.abs, 'length', null, function(){return 'fresh';});assert.sameValue(Math.abs.length,0,'required');"# = some false := by kernel_rfl

end JsProof.Test262.MethodReadonly.Controls

#print axioms JsProof.Test262.MethodReadonly.Controls.readonly_function
#print axioms JsProof.Test262.MethodReadonly.Controls.readonly_map
#print axioms JsProof.Test262.MethodReadonly.Controls.readonly_exec
#print axioms JsProof.Test262.MethodReadonly.Controls.readonly_length
#print axioms JsProof.Test262.MethodReadonly.Controls.readonly_bad
#print axioms JsProof.Test262.MethodReadonly.Controls.readonly_wrong_zero
