import Test262TypedArrayBigConversion
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.TypedArrayBigConversion.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem wrong_helper : accepted "testWithTypedArrayConstructors(function(C,make){let a=new C(make(2));a[0]='7';assert.sameValue(a[0],7n);},null,null,[\"immutable\"]);" = false := by kernel_rfl

theorem duplicate : accepted "testWithBigIntTypedArrayConstructors(function(C,C){let a=new C(make(2));a[0]='7';assert.sameValue(a[0],7n);},null,null,[\"immutable\"]);" = false := by kernel_rfl

theorem shadow : accepted "testWithBigIntTypedArrayConstructors(function(Math,make){let a=new Math(make(2));a[0]='7';assert.sameValue(a[0],7n);},null,null,[\"immutable\"]);" = false := by kernel_rfl

theorem missing_exclusion : accepted "testWithBigIntTypedArrayConstructors(function(C,make){let a=new C(make(2));a[0]='7';assert.sameValue(a[0],7n);});" = false := by kernel_rfl

theorem wrong_factory : accepted "testWithBigIntTypedArrayConstructors(function(C,make){let a=new C(mk(2));a[0]='7';assert.sameValue(a[0],7n);},null,null,[\"immutable\"]);" = false := by kernel_rfl

theorem wrong_target : accepted "testWithBigIntTypedArrayConstructors(function(C,make){let a=new C(make(2));other[0]='7';assert.sameValue(a[0],7n);},null,null,[\"immutable\"]);" = false := by kernel_rfl

theorem outer_state : accepted "testWithBigIntTypedArrayConstructors(function(C,make){let a=new C(make(2));C[0]='7';assert.sameValue(a[0],7n);},null,null,[\"immutable\"]);" = false := by kernel_rfl

theorem unobserved : accepted "testWithBigIntTypedArrayConstructors(function(C,make){let a=new C(make(2));a[0]='1';},null,null,[\"immutable\"]);" = false := by kernel_rfl

theorem not_new : accepted "testWithBigIntTypedArrayConstructors(function(C,make){let a=new C(make(2));a[0]=1n;assert.sameValue(a[0],1n);},null,null,[\"immutable\"]);" = false := by kernel_rfl

theorem wrong_key : accepted "testWithBigIntTypedArrayConstructors(function(C,make){let a=new C(make(2));a.x=\"7\";assert.sameValue(a[0],7n);},null,null,[\"immutable\"]);" = false := by kernel_rfl

theorem side_effect : accepted "testWithBigIntTypedArrayConstructors(function(C,make){let a=new C(make(2));let inc=1;a[0]='7';assert.sameValue(a[0],7n);},null,null,[\"immutable\"]);" = false := by kernel_rfl

theorem method : accepted "testWithBigIntTypedArrayConstructors(function(C,make){let a=new C(make(2));a[0]=BigInt('7');a[0]='7';assert.sameValue(a[0],7n);},null,null,[\"immutable\"]);" = false := by kernel_rfl

theorem unsupported_pow : accepted "testWithBigIntTypedArrayConstructors(function(C,make){let a=new C(make(2));assert.throws(TypeError,function(){a[0]=Math.pow(1,3n);});},null,null,[\"immutable\"]);" = false := by kernel_rfl

theorem unexpected_operation : accepted "testWithBigIntTypedArrayConstructors(function(C,make){let a=new C(make(2));assert.throws(RangeError,function(){a[0]=Math.pow(2,63);});},null,null,[\"immutable\"]);" = false := by kernel_rfl

theorem forged : accepted "testWithBigIntTypedArrayConstructors(function(C,make){let a=new C(make(2));assert.throws(TypeError,function(){a[0]=other.pow(2,63);});},null,null,[\"immutable\"]);" = false := by kernel_rfl

theorem tail : accepted "testWithBigIntTypedArrayConstructors(function(C,make){let a=new C(make(2));a[0]='7';assert.sameValue(a[0],7n);},null,null,[\"immutable\"]);foo();" = false := by kernel_rfl

end JsProof.Test262.TypedArrayBigConversion.Boundary

#print axioms JsProof.Test262.TypedArrayBigConversion.Boundary.wrong_helper
#print axioms JsProof.Test262.TypedArrayBigConversion.Boundary.duplicate
#print axioms JsProof.Test262.TypedArrayBigConversion.Boundary.shadow
#print axioms JsProof.Test262.TypedArrayBigConversion.Boundary.missing_exclusion
#print axioms JsProof.Test262.TypedArrayBigConversion.Boundary.wrong_factory
#print axioms JsProof.Test262.TypedArrayBigConversion.Boundary.wrong_target
#print axioms JsProof.Test262.TypedArrayBigConversion.Boundary.outer_state
#print axioms JsProof.Test262.TypedArrayBigConversion.Boundary.unobserved
#print axioms JsProof.Test262.TypedArrayBigConversion.Boundary.not_new
#print axioms JsProof.Test262.TypedArrayBigConversion.Boundary.wrong_key
#print axioms JsProof.Test262.TypedArrayBigConversion.Boundary.side_effect
#print axioms JsProof.Test262.TypedArrayBigConversion.Boundary.method
#print axioms JsProof.Test262.TypedArrayBigConversion.Boundary.unsupported_pow
#print axioms JsProof.Test262.TypedArrayBigConversion.Boundary.unexpected_operation
#print axioms JsProof.Test262.TypedArrayBigConversion.Boundary.forged
#print axioms JsProof.Test262.TypedArrayBigConversion.Boundary.tail
