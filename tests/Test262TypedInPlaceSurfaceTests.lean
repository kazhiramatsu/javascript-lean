import Test262TypedInPlaceSurface
import Test262Reflexivity

/-!
Ordinary properties, numeric sort and ASI controls on independent scripts.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedInPlaceSurface
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.TypedInPlaceSurface.issued
#print axioms JsProof.Test262.TypedInPlaceSurface.Ordinary.projected
#print axioms JsProof.Test262.TypedInPlaceSurface.Ordinary.preserved
#print axioms JsProof.Test262.TypedInPlaceSurface.returned
#print axioms JsProof.Objects.TypedArrays.Order.schedule
#print axioms JsProof.Test262.TypedInPlaceSurface.Override.sorted
#print axioms JsProof.Test262.TypedInPlaceSurface.verified
#print axioms JsProof.Test262.TypedInPlaceSurface.passBoth

def probe (a : Area) (s : String) := match lexAll s with
  | .ok ts => (parse a ts).any (verify a)
  | _ => false

theorem normal : probe .props "var s=Symbol('slot');testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample,result; sample=new TA(makeCtorArg(3));sample.foo=5;sample.bar='x';sample[s]=true;result=sample.reverse();assert.sameValue(result.foo,5);assert.sameValue(result.bar,'x');assert.sameValue(result[s],true);},null,null,['immutable']);" = true := by kernel_rfl
theorem lostName : probe .props "var s=Symbol('slot');testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample,result; sample=new TA(makeCtorArg(3));sample.foo=5;sample.bar='x';sample[s]=true;result=sample.reverse();assert.sameValue(result.foo,5);assert.sameValue(result.bar,'xx');assert.sameValue(result[s],true);},null,null,['immutable']);" = false := by kernel_rfl
theorem lostTag : probe .props "var s=Symbol('slot');testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample,result; sample=new TA(makeCtorArg(3));sample.foo=5;sample.bar='x';sample[s]=true;result=sample.reverse();assert.sameValue(result.foo,5);assert.sameValue(result.bar,'x');assert.sameValue(result[s],false);},null,null,['immutable']);" = false := by kernel_rfl
theorem symbolAlias : probe .props "var s=Symbol('slot');testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample,result; sample=new TA(makeCtorArg(3));sample.foo=5;sample.bar='x';sample.s=true;result=sample.reverse();assert.sameValue(result.foo,5);assert.sameValue(result.bar,'x');assert.sameValue(result[s],true);},null,null,['immutable']);" = false := by kernel_rfl
theorem noCall : probe .primitive "var toStringCalled=false;BigInt.prototype.toString=function(){toStringCalled=true;}\ntestWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([9n,2n,15n]));var result=sample.sort();assert.sameValue(toStringCalled,false);assert(compareArray(result,[2n,9n,15n]));},null,null,['immutable']);" = true := by kernel_rfl
theorem numbers : probe .primitive "var toStringCalled=false;Number.prototype.toString=function(){toStringCalled=true;};testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([9,2,15]));var result=sample.sort();assert.sameValue(toStringCalled,false);assert(compareArray(result,[2,9,15]));},null,null,['immutable']);" = true := by kernel_rfl
theorem wrongType : probe .primitive "var toStringCalled=false;Number.prototype.toString=function(){toStringCalled=true;}\ntestWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([9n,2n,15n]));var result=sample.sort();assert.sameValue(toStringCalled,false);assert(compareArray(result,[2n,9n,15n]));},null,null,['immutable']);" = false := by kernel_rfl
theorem lexical : probe .primitive "var toStringCalled=false;Number.prototype.toString=function(){toStringCalled=true;};testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([9,2,15]));var result=sample.sort();assert.sameValue(toStringCalled,false);assert(compareArray(result,[15,2,9]));},null,null,['immutable']);" = false := by kernel_rfl
theorem wrongFlag : probe .primitive "var toStringCalled=false;BigInt.prototype.toString=function(){toStringCalled=true;}\ntestWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([9n,2n,15n]));var result=sample.sort();assert.sameValue(toStringCalled,true);assert(compareArray(result,[2n,9n,15n]));},null,null,['immutable']);" = false := by kernel_rfl
theorem asi : probe .primitive "var toStringCalled=false;BigInt.prototype.toString=function(){toStringCalled=true;} testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([9n,2n,15n]));var result=sample.sort();assert.sameValue(toStringCalled,false);assert(compareArray(result,[2n,9n,15n]));},null,null,['immutable']);" = false := by kernel_rfl



#print axioms JsProof.Test262.TypedInPlaceSurface.normal
#print axioms JsProof.Test262.TypedInPlaceSurface.lostName
#print axioms JsProof.Test262.TypedInPlaceSurface.lostTag
#print axioms JsProof.Test262.TypedInPlaceSurface.symbolAlias
#print axioms JsProof.Test262.TypedInPlaceSurface.noCall
#print axioms JsProof.Test262.TypedInPlaceSurface.numbers
#print axioms JsProof.Test262.TypedInPlaceSurface.wrongType
#print axioms JsProof.Test262.TypedInPlaceSurface.lexical
#print axioms JsProof.Test262.TypedInPlaceSurface.wrongFlag
#print axioms JsProof.Test262.TypedInPlaceSurface.asi
end JsProof.Test262.TypedInPlaceSurface
