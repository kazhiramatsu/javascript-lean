import Test262PrimitiveConstructor
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.PrimitiveConstructor.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem probe_big : checked r#"assert.sameValue(isConstructor(BigInt),true);"# = some true := by kernel_rfl

theorem probe_sym : checked r#"assert.sameValue(isConstructor(Symbol),true);"# = some true := by kernel_rfl

theorem probe_ordinary : checked r#"assert(isConstructor(Symbol));assert.sameValue(Object.getPrototypeOf(Symbol),Function.prototype);"# = some true := by kernel_rfl

theorem probe_symbol_body : checked r#"assert.sameValue(isConstructor(Symbol),true);assert.throws(TypeError,()=>{new Symbol('hello');});"# = some true := by kernel_rfl

theorem probe_big_body : checked r#"assert.sameValue(isConstructor(BigInt),true);assert.throws(TypeError,()=>{new BigInt(1n);});"# = some true := by kernel_rfl

theorem probe_ctor_different : checked r#"assert.sameValue(isConstructor(BigInt),true);assert.sameValue(Object.getPrototypeOf(Symbol),Function.prototype);assert.throws(TypeError,()=>{new BigInt({valueOf(){throw new Test262Error();}});});"# = some true := by kernel_rfl

theorem probe_invalid_expectation : checked r#"assert.sameValue(isConstructor(BigInt),false);"# = some false := by kernel_rfl

theorem probe_invalid_symbol : checked r#"assert.sameValue(isConstructor(Symbol),false);"# = some false := by kernel_rfl

theorem probe_not_instance : checked r#"assert.sameValue(isConstructor(BigInt),true);assert.sameValue(Object.getPrototypeOf(BigInt),BigInt.prototype);"# = some false := by kernel_rfl

theorem probe_object_link : checked r#"assert.sameValue(isConstructor(Symbol),true);assert.sameValue(Object.getPrototypeOf(Symbol),Object.prototype);"# = some false := by kernel_rfl

theorem probe_wrong_throw : checked r#"assert.sameValue(isConstructor(BigInt),true);assert.throws(RangeError,()=>{new BigInt(0.5);});"# = some false := by kernel_rfl

theorem probe_fails_after : checked r#"assert.sameValue(isConstructor(BigInt),true);assert.throws(TypeError,()=>{new BigInt(0);});assert.throws(SyntaxError,()=>{new Symbol(0);});"# = some false := by kernel_rfl

end JsProof.Test262.PrimitiveConstructor.Controls

#print axioms JsProof.Test262.PrimitiveConstructor.Controls.probe_big
#print axioms JsProof.Test262.PrimitiveConstructor.Controls.probe_sym
#print axioms JsProof.Test262.PrimitiveConstructor.Controls.probe_ordinary
#print axioms JsProof.Test262.PrimitiveConstructor.Controls.probe_symbol_body
#print axioms JsProof.Test262.PrimitiveConstructor.Controls.probe_big_body
#print axioms JsProof.Test262.PrimitiveConstructor.Controls.probe_ctor_different
#print axioms JsProof.Test262.PrimitiveConstructor.Controls.probe_invalid_expectation
#print axioms JsProof.Test262.PrimitiveConstructor.Controls.probe_invalid_symbol
#print axioms JsProof.Test262.PrimitiveConstructor.Controls.probe_not_instance
#print axioms JsProof.Test262.PrimitiveConstructor.Controls.probe_object_link
#print axioms JsProof.Test262.PrimitiveConstructor.Controls.probe_wrong_throw
#print axioms JsProof.Test262.PrimitiveConstructor.Controls.probe_fails_after
