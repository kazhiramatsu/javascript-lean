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

theorem covers_prototype : checked r#"if (String.prototype.includes.prototype !== undefined) { throw new Test262Error('unexpected' + String.prototype.includes.prototype); }"# = some true := by kernel_rfl

theorem covers_arity : checked r#"assert.sameValue(RegExp.prototype.test.hasOwnProperty('length'),true,'required');assert.sameValue(RegExp.prototype.test.length,1,'required');"# = some true := by kernel_rfl

theorem covers_static : checked r#"assert(!!Math.max.hasOwnProperty('length'));assert.sameValue(Math.max.length,2,'required');"# = some true := by kernel_rfl

theorem covers_wrong : checked r#"if (!(String.prototype.slice.hasOwnProperty('length'))) { throw new Test262Error('unexpected' + String.prototype.slice.hasOwnProperty('length')); }if (String.prototype.slice.length !== 1) { throw new Test262Error('unexpected' + String.prototype.slice.length); }"# = some false := by kernel_rfl

theorem covers_wrong_static : checked r#"if (!(Math.abs.hasOwnProperty('length'))) { throw new Test262Error('unexpected' + Math.abs.hasOwnProperty('length')); }if (Math.abs.length !== 2) { throw new Test262Error('unexpected' + Math.abs.length); }"# = some false := by kernel_rfl

theorem covers_zero : checked r#"assert.sameValue(Function.prototype.toString.hasOwnProperty('length'),true,'required');assert.sameValue(Function.prototype.toString.length,0,'required');"# = some true := by kernel_rfl

theorem covers_delete : checked r#"if (!(String.prototype.endsWith.hasOwnProperty('length'))) { throw new Test262Error('unexpected' + String.prototype.endsWith.hasOwnProperty('length')); }if (!(delete String.prototype.endsWith.length)) { throw new Test262Error('unexpected' + delete String.prototype.endsWith.length); }if (String.prototype.endsWith.hasOwnProperty('length')) { throw new Test262Error('unexpected' + String.prototype.endsWith.hasOwnProperty('length')); }"# = some true := by kernel_rfl

theorem covers_double : checked r#"assert(!!Object.prototype.propertyIsEnumerable.hasOwnProperty('length'));assert(!!delete Object.prototype.propertyIsEnumerable.length);assert(!Object.prototype.propertyIsEnumerable.hasOwnProperty('length'));"# = some true := by kernel_rfl

theorem covers_delete_same : checked r#"assert.sameValue(RegExp.prototype.exec.hasOwnProperty('length'),true,'required');assert.sameValue(delete RegExp.prototype.exec.length,true,'required');assert.sameValue(RegExp.prototype.exec.hasOwnProperty('length'),false,'required');"# = some true := by kernel_rfl

theorem covers_delete_short : checked r#"assert(!!Object.prototype.isPrototypeOf.hasOwnProperty('length'),'own');assert(!!delete Object.prototype.isPrototypeOf.length,'configurable');"# = some true := by kernel_rfl

end JsProof.Test262.MethodTraits.Controls

#print axioms JsProof.Test262.MethodTraits.Controls.covers_prototype
#print axioms JsProof.Test262.MethodTraits.Controls.covers_arity
#print axioms JsProof.Test262.MethodTraits.Controls.covers_static
#print axioms JsProof.Test262.MethodTraits.Controls.covers_wrong
#print axioms JsProof.Test262.MethodTraits.Controls.covers_wrong_static
#print axioms JsProof.Test262.MethodTraits.Controls.covers_zero
#print axioms JsProof.Test262.MethodTraits.Controls.covers_delete
#print axioms JsProof.Test262.MethodTraits.Controls.covers_double
#print axioms JsProof.Test262.MethodTraits.Controls.covers_delete_same
#print axioms JsProof.Test262.MethodTraits.Controls.covers_delete_short
