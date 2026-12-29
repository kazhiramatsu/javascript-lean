import Test262TypedReverse
import Test262Reflexivity

/-!
Independent same-buffer examples and mutated size, identity and alias assertions.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedReverse
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 4096

#print axioms JsProof.Objects.TypedArrays.Mirror.involution
#print axioms JsProof.Test262.TypedIndices.bounded
#print axioms JsProof.Test262.TypedSwaps.execute
#print axioms JsProof.Test262.TypedSwaps.Complete.inside
#print axioms JsProof.Test262.TypedSwaps.Complete.outside
#print axioms JsProof.Test262.TypedSwaps.Steps.count
#print axioms JsProof.Test262.TypedSwaps.Steps.suffix
#print axioms JsProof.Test262.TypedSwaps.Steps.blank
#print axioms JsProof.Test262.TypedReverse.Turn.execute
#print axioms JsProof.Test262.TypedReverse.coupled
#print axioms JsProof.Test262.TypedReverse.sequence
#print axioms JsProof.Test262.TypedReverse.verified
#print axioms JsProof.Test262.TypedReverse.passBoth

def probe (a : Area) (s : String) := match lexAll s with
  | .ok ts => (parse a ts).any (verify a)
  | _ => false

theorem same : probe .identity "var buffer=new ArrayBuffer(64);testWithTypedArrayConstructors(function(TA){var sample,result,expectedLength;sample=new TA(buffer,0);expectedLength=sample.length;result=sample.reverse();assert.sameValue(result,sample);assert.sameValue(sample.buffer,buffer);assert.sameValue(sample.length,expectedLength);sample=new TA(buffer,0,0);result=sample.reverse();assert.sameValue(result,sample);assert.sameValue(sample.buffer,buffer);assert.sameValue(sample.length,0);},null,['passthrough']);" = true := by kernel_rfl
theorem odd : probe .views "var buffer=new ArrayBuffer(64);testWithBigIntTypedArrayConstructors(function(TA){var sample=new TA(buffer,0,4);var other=new TA(buffer,0,5);sample[0]=9n;sample[1]=0n;sample[2]=5n;sample[3]=2n;other[4]=3n;sample.reverse();assert(compareArray(sample,[2n,5n,0n,9n]));assert(compareArray(other,[2n,5n,0n,9n,3n]));sample[0]=8n;sample[1]=7n;sample[2]=1n;sample[3]=6n;other[4]=4n;other.reverse();assert(compareArray(other,[4n,6n,1n,7n,8n]));assert(compareArray(sample,[4n,6n,1n,7n]));},null,['passthrough']);" = true := by kernel_rfl
theorem inside : probe .views "var buffer=new ArrayBuffer(64);testWithTypedArrayConstructors(function(TA){var sample=new TA(buffer,0,4);var other=new TA(buffer,0,5);sample[0]=6;sample[1]=5;sample[2]=5;sample[3]=2;other[4]=1;sample.reverse();assert(compareArray(sample,[2,5,5,6]));assert(compareArray(other,[2,5,5,6,1]));sample[0]=4;sample[1]=1;sample[2]=9;sample[3]=1;other[4]=3;other.reverse();assert(compareArray(other,[3,1,9,1,4]));assert(compareArray(sample,[3,1,9,1]));},null,['passthrough']);" = true := by kernel_rfl
theorem shortBuffer : probe .identity "var buffer=new ArrayBuffer(32);testWithTypedArrayConstructors(function(TA){var sample,result,expectedLength;sample=new TA(buffer,0);expectedLength=sample.length;result=sample.reverse();assert.sameValue(result,sample);assert.sameValue(sample.buffer,buffer);assert.sameValue(sample.length,expectedLength);sample=new TA(buffer,0,0);result=sample.reverse();assert.sameValue(result,sample);assert.sameValue(sample.buffer,buffer);assert.sameValue(sample.length,0);},null,['passthrough']);" = false := by kernel_rfl
theorem wrongSize : probe .identity "var buffer=new ArrayBuffer(64);testWithTypedArrayConstructors(function(TA){var sample,result,expectedLength;sample=new TA(buffer,0);expectedLength=sample.length;result=sample.reverse();assert.sameValue(result,sample);assert.sameValue(sample.buffer,buffer);assert.sameValue(sample.length,expectedLength);sample=new TA(buffer,0,0);result=sample.reverse();assert.sameValue(result,sample);assert.sameValue(sample.buffer,buffer);assert.sameValue(sample.length,1);},null,['passthrough']);" = false := by kernel_rfl
theorem wrongTail : probe .views "var buffer=new ArrayBuffer(64);testWithBigIntTypedArrayConstructors(function(TA){var sample=new TA(buffer,0,4);var other=new TA(buffer,0,5);sample[0]=9n;sample[1]=0n;sample[2]=5n;sample[3]=2n;other[4]=3n;sample.reverse();assert(compareArray(sample,[2n,5n,0n,9n]));assert(compareArray(other,[2n,5n,0n,9n,2n]));sample[0]=8n;sample[1]=7n;sample[2]=1n;sample[3]=6n;other[4]=4n;other.reverse();assert(compareArray(other,[4n,6n,1n,7n,8n]));assert(compareArray(sample,[4n,6n,1n,7n]));},null,['passthrough']);" = false := by kernel_rfl
theorem wrongReceiver : probe .views "var buffer=new ArrayBuffer(64);testWithTypedArrayConstructors(function(TA){var sample=new TA(buffer,0,4);var other=new TA(buffer,0,5);sample[0]=6;sample[1]=5;sample[2]=5;sample[3]=2;other[4]=1;sample.reverse();assert(compareArray(sample,[2,5,5,6]));assert(compareArray(other,[2,5,5,6,1]));sample[0]=4;sample[1]=1;sample[2]=9;sample[3]=1;other[4]=3;sample.reverse();assert(compareArray(other,[3,1,9,1,4]));assert(compareArray(sample,[3,1,9,1]));},null,['passthrough']);" = false := by kernel_rfl
theorem wrongId : probe .identity "var buffer=new ArrayBuffer(64);testWithTypedArrayConstructors(function(TA){var sample,result,expectedLength;sample=new TA(buffer,0);expectedLength=sample.length;result=sample.reverse();assert.sameValue(result,buffer);assert.sameValue(sample.buffer,buffer);assert.sameValue(sample.length,expectedLength);sample=new TA(buffer,0,0);result=sample.reverse();assert.sameValue(result,sample);assert.sameValue(sample.buffer,buffer);assert.sameValue(sample.length,0);},null,['passthrough']);" = false := by kernel_rfl



#print axioms JsProof.Test262.TypedReverse.same
#print axioms JsProof.Test262.TypedReverse.odd
#print axioms JsProof.Test262.TypedReverse.inside
#print axioms JsProof.Test262.TypedReverse.shortBuffer
#print axioms JsProof.Test262.TypedReverse.wrongSize
#print axioms JsProof.Test262.TypedReverse.wrongTail
#print axioms JsProof.Test262.TypedReverse.wrongReceiver
#print axioms JsProof.Test262.TypedReverse.wrongId
end JsProof.Test262.TypedReverse
