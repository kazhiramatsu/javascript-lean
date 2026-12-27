import Test262TypedArrayInheritance
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.TypedArrayInheritance.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem shadow_bind : accepted "testWithTypedArrayConstructors(function(TypedArray){assert.sameValue(TypedArray.hasOwnProperty(\"of\"),false);},null,[\"passthrough\"]);" = false := by kernel_rfl

theorem assert_shadow : accepted "testWithTypedArrayConstructors(function(assert){assert.sameValue(assert.hasOwnProperty(\"of\"),false);},null,[\"passthrough\"]);" = false := by kernel_rfl

theorem symbol_shadow : accepted "testWithTypedArrayConstructors(function(Symbol){assert.sameValue(Symbol.prototype.hasOwnProperty(Symbol.iterator),false);},null,[\"passthrough\"]);" = false := by kernel_rfl

theorem wrong_base : accepted "testWithTypedArrayConstructors(function(T){assert.sameValue(X.prototype.hasOwnProperty(\"keys\"),false);},null,[\"passthrough\"]);" = false := by kernel_rfl

theorem unbound_expected : accepted "testWithTypedArrayConstructors(function(T){assert.sameValue(T.of,X.of);assert.sameValue(T.hasOwnProperty(\"of\"),false);},null,[\"passthrough\"]);" = false := by kernel_rfl

theorem different_owner : accepted "testWithTypedArrayConstructors(function(T){assert.sameValue(T.of,TypedArray.of);assert.sameValue(T.hasOwnProperty(\"from\"),false);},null,[\"passthrough\"]);" = false := by kernel_rfl

theorem unselected : accepted "testWithTypedArrayConstructors(function(T){assert.sameValue(T.prototype.hasOwnProperty(\"keys\"),false);},[Uint8Array],[\"passthrough\"]);" = false := by kernel_rfl

theorem factory : accepted "testWithTypedArrayConstructors(function(T){assert.sameValue(T.prototype.hasOwnProperty(\"keys\"),false);},null,[\"array\"]);" = false := by kernel_rfl

theorem empty_selection : accepted "testWithTypedArrayConstructors(function(T){assert.sameValue(T.prototype.hasOwnProperty(\"keys\"),false);},null,[]);" = false := by kernel_rfl

theorem extra_parameter : accepted "testWithTypedArrayConstructors(function(T,U){assert.sameValue(T.prototype.hasOwnProperty(\"keys\"),false);},null,[\"passthrough\"]);" = false := by kernel_rfl

theorem trailing : accepted "testWithTypedArrayConstructors(function(T){assert.sameValue(T.prototype.hasOwnProperty(\"keys\"),false);},null,[\"passthrough\"]);throw 1;" = false := by kernel_rfl

theorem extra_effect : accepted "testWithTypedArrayConstructors(function(T){assert.sameValue(T.prototype.hasOwnProperty(\"keys\"),false);T.x=0;},null,[\"passthrough\"]);" = false := by kernel_rfl

theorem unresolved_name : accepted "assert.sameValue(Object.getPrototypeOf(Unknown),TypedArray);" = false := by kernel_rfl

theorem wrong_parent : accepted "assert.sameValue(Object.getPrototypeOf(Int8Array),Array);" = false := by kernel_rfl

theorem user_computed : accepted "testWithTypedArrayConstructors(function(T){assert.sameValue(T.hasOwnProperty(makeKey()),false);},null,[\"passthrough\"]);" = false := by kernel_rfl

end JsProof.Test262.TypedArrayInheritance.Boundary

#print axioms JsProof.Test262.TypedArrayInheritance.Boundary.shadow_bind
#print axioms JsProof.Test262.TypedArrayInheritance.Boundary.assert_shadow
#print axioms JsProof.Test262.TypedArrayInheritance.Boundary.symbol_shadow
#print axioms JsProof.Test262.TypedArrayInheritance.Boundary.wrong_base
#print axioms JsProof.Test262.TypedArrayInheritance.Boundary.unbound_expected
#print axioms JsProof.Test262.TypedArrayInheritance.Boundary.different_owner
#print axioms JsProof.Test262.TypedArrayInheritance.Boundary.unselected
#print axioms JsProof.Test262.TypedArrayInheritance.Boundary.factory
#print axioms JsProof.Test262.TypedArrayInheritance.Boundary.empty_selection
#print axioms JsProof.Test262.TypedArrayInheritance.Boundary.extra_parameter
#print axioms JsProof.Test262.TypedArrayInheritance.Boundary.trailing
#print axioms JsProof.Test262.TypedArrayInheritance.Boundary.extra_effect
#print axioms JsProof.Test262.TypedArrayInheritance.Boundary.unresolved_name
#print axioms JsProof.Test262.TypedArrayInheritance.Boundary.wrong_parent
#print axioms JsProof.Test262.TypedArrayInheritance.Boundary.user_computed
