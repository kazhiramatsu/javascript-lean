import Test262MethodTraits
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.MethodTraits.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem iterate_hidden : checked r#"if (!(String.prototype.substring.hasOwnProperty('length'))) { throw new Test262Error('unexpected' + String.prototype.substring.hasOwnProperty('length')); }if (String.prototype.substring.propertyIsEnumerable('length')) { throw new Test262Error('unexpected' + String.prototype.substring.propertyIsEnumerable('length')); }var count=0;for(var key in String.prototype.substring){if(key==='length')count++;}if (count !== 0) { throw new Test262Error('unexpected' + count); }"# = some true := by kernel_rfl

theorem iterate_braces : checked r#"assert.sameValue(RegExp.prototype.exec.hasOwnProperty('length'),true,'required');assert.sameValue(RegExp.prototype.exec.propertyIsEnumerable('length'),false,'required');var count=0;for(var key in RegExp.prototype.exec){if(key==='length'){count++;}}assert.sameValue(count,0,'required');"# = some true := by kernel_rfl

theorem iterate_each : checked r#"assert(!!Object.prototype.valueOf.hasOwnProperty('length'));assert(!Object.prototype.valueOf.propertyIsEnumerable('length'));for(var key in Object.prototype.valueOf){assert.notSameValue(key,'length');}"# = some true := by kernel_rfl

theorem iterate_bad_count : checked r#"if (!(String.prototype.charAt.hasOwnProperty('length'))) { throw new Test262Error('unexpected' + String.prototype.charAt.hasOwnProperty('length')); }if (String.prototype.charAt.propertyIsEnumerable('length')) { throw new Test262Error('unexpected' + String.prototype.charAt.propertyIsEnumerable('length')); }var count=0;for(var key in String.prototype.charAt){if(key==='length')count++;}if (count !== 1) { throw new Test262Error('unexpected' + count); }"# = some false := by kernel_rfl

theorem iterate_wrong_braces : checked r#"assert.sameValue(RegExp.prototype.test.hasOwnProperty('length'),true,'required');assert.sameValue(RegExp.prototype.test.propertyIsEnumerable('length'),false,'required');var count=0;for(var key in RegExp.prototype.test){if(key==='length'){count++;}}assert.sameValue(count,3,'required');"# = some false := by kernel_rfl

end JsProof.Test262.MethodTraits.Controls

#print axioms JsProof.Test262.MethodTraits.Controls.iterate_hidden
#print axioms JsProof.Test262.MethodTraits.Controls.iterate_braces
#print axioms JsProof.Test262.MethodTraits.Controls.iterate_each
#print axioms JsProof.Test262.MethodTraits.Controls.iterate_bad_count
#print axioms JsProof.Test262.MethodTraits.Controls.iterate_wrong_braces
