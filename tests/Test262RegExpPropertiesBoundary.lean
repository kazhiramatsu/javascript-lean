import Test262RegExpProperties
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpProperties.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_wrong_symbol : accepted "var x={};var fn=Object.getOwnPropertyDescriptor(RegExp,Symbol.match).get;assert.sameValue(fn.call(x),x);" = false := by kernel_rfl

theorem excluded_wrong_target : accepted "var x={};var fn=Object.getOwnPropertyDescriptor(Array,Symbol.species).get;assert.sameValue(fn.call(x),x);" = false := by kernel_rfl

theorem excluded_as_setter : accepted "var x={};var fn=Object.getOwnPropertyDescriptor(RegExp,Symbol.species).set;assert.sameValue(fn.call(x),x);" = false := by kernel_rfl

theorem excluded_same_binding : accepted "var x={};var x=Object.getOwnPropertyDescriptor(RegExp,Symbol.species).get;assert.sameValue(x.call(x),x);" = false := by kernel_rfl

theorem excluded_global_shadow : accepted "var Symbol={};var fn=Object.getOwnPropertyDescriptor(RegExp,Symbol.species).get;assert.sameValue(fn.call(Symbol),Symbol);" = false := by kernel_rfl

theorem excluded_wrong_field : accepted "assert.sameValue(RegExp.hasOwnProperty(\"constructor\"),true);" = false := by kernel_rfl

theorem excluded_wrong_key : accepted "assert.sameValue(RegExp.hasOwnProperty(\"prototype\"),true);assert.sameValue(RegExp.propertyIsEnumerable('prototype'),false);var z=5;for(var k in RegExp){if(x==='prototype'){z++;}}assert.sameValue(z,5);" = false := by kernel_rfl

theorem excluded_different_guard : accepted "assert.sameValue(RegExp.hasOwnProperty(\"prototype\"),true);assert.sameValue(RegExp.propertyIsEnumerable('prototype'),false);var z=6;for(var k in RegExp){if(k==='length'){z++;}}assert.sameValue(z,6);" = false := by kernel_rfl

theorem excluded_counter_eq_var : accepted "assert.sameValue(RegExp.hasOwnProperty(\"prototype\"),true);assert.sameValue(RegExp.propertyIsEnumerable('prototype'),false);var k=2;for(var k in RegExp){if(k==='prototype'){k++;}}assert.sameValue(k,2);" = false := by kernel_rfl

theorem excluded_trailing : accepted "assert.sameValue(RegExp.hasOwnProperty(\"prototype\"),true);assert.sameValue(RegExp.propertyIsEnumerable('prototype'),false);var z=2;for(var k in RegExp){if(k==='prototype'){z++;}}assert.sameValue(z,2);z++;" = false := by kernel_rfl

theorem excluded_large : accepted "assert.sameValue(RegExp.hasOwnProperty(\"prototype\"),true);assert.sameValue(RegExp.propertyIsEnumerable('prototype'),false);var z=256;for(var k in RegExp){if(k==='prototype'){z++;}}assert.sameValue(z,256);" = false := by kernel_rfl

theorem excluded_loose : accepted "assert.sameValue(RegExp.hasOwnProperty(\"prototype\"),true);assert.sameValue(RegExp.propertyIsEnumerable('prototype'),false);var z=4;for(var k in RegExp){if(k=='prototype'){z++;}}assert.sameValue(z,4);" = false := by kernel_rfl

theorem excluded_wrong_increment : accepted "assert.sameValue(RegExp.hasOwnProperty(\"prototype\"),true);assert.sameValue(RegExp.propertyIsEnumerable('prototype'),false);var z=4;for(var k in RegExp){if(k==='prototype'){k++;}}assert.sameValue(z,4);" = false := by kernel_rfl

theorem excluded_newline : accepted "assert.sameValue(RegExp.hasOwnProperty(\"prototype\"),true);assert.sameValue(RegExp.propertyIsEnumerable('prototype'),false);var z=4;for(var k in RegExp){if(k==='prototype'){z/*\n*/++;}}assert.sameValue(z,4);" = false := by kernel_rfl

theorem excluded_question_mark : accepted "assert.sameValue(RegExp.hasOwnProperty(\"prototype\"),true);assert.sameValue(RegExp.propertyIsEnumerable('prototype'),false);var z=4;for(var k in RegExp){if(k==='prototype'){z?;}}assert.sameValue(z,4);" = false := by kernel_rfl

end JsProof.Test262.RegExpProperties.Boundary

#print axioms JsProof.Test262.RegExpProperties.Boundary.excluded_wrong_symbol
#print axioms JsProof.Test262.RegExpProperties.Boundary.excluded_wrong_target
#print axioms JsProof.Test262.RegExpProperties.Boundary.excluded_as_setter
#print axioms JsProof.Test262.RegExpProperties.Boundary.excluded_same_binding
#print axioms JsProof.Test262.RegExpProperties.Boundary.excluded_global_shadow
#print axioms JsProof.Test262.RegExpProperties.Boundary.excluded_wrong_field
#print axioms JsProof.Test262.RegExpProperties.Boundary.excluded_wrong_key
#print axioms JsProof.Test262.RegExpProperties.Boundary.excluded_different_guard
#print axioms JsProof.Test262.RegExpProperties.Boundary.excluded_counter_eq_var
#print axioms JsProof.Test262.RegExpProperties.Boundary.excluded_trailing
#print axioms JsProof.Test262.RegExpProperties.Boundary.excluded_large
#print axioms JsProof.Test262.RegExpProperties.Boundary.excluded_loose
#print axioms JsProof.Test262.RegExpProperties.Boundary.excluded_wrong_increment
#print axioms JsProof.Test262.RegExpProperties.Boundary.excluded_newline
#print axioms JsProof.Test262.RegExpProperties.Boundary.excluded_question_mark
