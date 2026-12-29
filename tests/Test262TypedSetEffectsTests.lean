import Test262TypedSetLate
import Test262Reflexivity

/-!
Visible writes before abrupt exits, callback-time observations,
source mutation and detachment controls.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetEffects
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArraySetup (factories)
open TypedArrayStates (Layout targetId target bufferId)
open TypedArrayIndex (Sample Prepared)
open ByteConversions (Column atIndex)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises simple same finish nat increment)
open TypedArrays.Transfer (Context End Ops Runs Status Info Phase)
open TypedArrays.Species (number)
open Assign (lengthKey indexKey)


open TypedSetGate (isBig)
open TypedSetGate.Id (first obj thrower valueOf)
open TypedSetStore (Edit Edits image)
open TypedSetGate.Read (create literal endOf)
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.TypedSetEffects.lexAll
#print axioms JsProof.Test262.TypedSetEffects.parse
#print axioms JsProof.Test262.TypedSetEffects.verify
#print axioms JsProof.Test262.TypedSetEffects.assigned
#print axioms JsProof.Test262.TypedSetEffects.after_cut
#print axioms JsProof.Test262.TypedSetEffects.after_rewrite
#print axioms JsProof.Test262.TypedSetEffects.Observation.prefix
#print axioms JsProof.Test262.TypedSetEffects.Observation.concrete
#print axioms JsProof.Test262.TypedSetEffects.observed
#print axioms JsProof.Test262.TypedSetEffects.Observed.later
#print axioms JsProof.Test262.TypedSetEffects.concrete
#print axioms JsProof.Test262.TypedSetEffects.verified
#print axioms JsProof.Test262.TypedSetEffects.Executed.snapshots
#print axioms JsProof.Test262.TypedSetEffects.passBoth
#print axioms JsProof.Test262.TypedSetStore.image
#print axioms JsProof.Test262.TypedSetStore.admitted
#print axioms JsProof.Test262.TypedSetStore.size
#print axioms JsProof.Test262.TypedSetStore.modified
#print axioms JsProof.Test262.TypedSetStore.retained
#print axioms JsProof.Test262.TypedSetStore.image_here
#print axioms JsProof.Test262.TypedSetStore.image_away
#print axioms JsProof.Test262.TypedSetStore.each
#print axioms JsProof.Test262.TypedSetStore.Readable.canonical
#print axioms JsProof.Test262.TypedSetStore.Readable.read
#print axioms JsProof.Test262.TypedSetStore.unrelated
#print axioms JsProof.Test262.TypedSetStore.Applied.readable
#print axioms JsProof.Test262.TypedSetStore.Applied.before
#print axioms JsProof.Test262.TypedSetStore.Applied.prefixes
#print axioms JsProof.Test262.TypedSetStore.Readable.overwrite
#print axioms JsProof.Test262.TypedSetStore.applyAll
#print axioms JsProof.Test262.TypedSetStore.concrete
#print axioms JsProof.Test262.TypedSetStore.represented
#print axioms JsProof.Test262.TypedSetStore.put_order
#print axioms JsProof.Test262.TypedSetStore.scalar_value
#print axioms JsProof.Test262.TypedSetStore.ignored
#print axioms JsProof.Test262.TypedSetStore.conversion_error
#print axioms JsProof.Test262.TypedSetLate.passBoth

def probe (late : Bool) (s : String) :=
  match lexAll s with
  | .ok ts => if late then (parseLate ts).any (check true) else (parse ts).any verify
  | _ => false

theorem getter_throws : probe false "testWithTypedArrayConstructors(function(TA,makeCtorArg){var obj={length:3,\"0\":16,\"2\":4};Object.defineProperty(obj,\"1\",{get:function(){throw new Test262Error();}});var sample=new TA(makeCtorArg([3,4,5]));assert.throws(Test262Error,function(){sample.set(obj);});assert(compareArray(sample,[16,4,5]),'seen');},null,null,[\"immutable\"]);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedSetEffects.getter_throws

theorem coercion_throws : probe false "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var obj={length:3,\"0\":16n,\"1\":{valueOf:function(){throw new Test262Error();}},\"2\":4n};var sample=new TA(makeCtorArg([3n,4n,5n]));assert.throws(Test262Error,function(){sample.set(obj);});assert(compareArray(sample,[16n,4n,5n]),'seen');},null,null,[\"immutable\"]);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedSetEffects.coercion_throws

theorem symbol_throws : probe false "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var obj={length:3,\"0\":16n,\"1\":Symbol('1'),\"2\":4n};var sample=new TA(makeCtorArg([3n,4n,5n]));assert.throws(TypeError,function(){sample.set(obj);});assert(compareArray(sample,[16n,4n,5n]),'seen');},null,null,[\"immutable\"]);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedSetEffects.symbol_throws

theorem dynamic_values : probe false "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg(3));var obj={length:3,\"1\":4,\"2\":7};Object.defineProperty(obj,0,{get:function(){obj[2]=6;obj[1]=13;return 12;}});sample.set(obj);assert(compareArray(sample,[12,13,6]),'seen');},null,null,[\"immutable\"]);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedSetEffects.dynamic_values

theorem order : probe false "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg(3));var calls=[];var obj={length:2};Object.defineProperty(obj,0,{get:function(){calls.push(0);calls.push(sample.join());return 14;}});Object.defineProperty(obj,1,{get:function(){calls.push(1);calls.push(sample.join());return 22;}});Object.defineProperty(obj,2,{get:function(){throw new Test262Error('unused');}});sample.set(obj,1);assert(compareArray(sample,[0,14,22]),'seen');assert(compareArray(calls,[0,\"0,0,0\",1,\"0,14,0\"]),'seen');},null,null,[\"immutable\"]);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedSetEffects.order

theorem order_big : probe false "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg(3));var calls=[];var obj={length:2};Object.defineProperty(obj,0,{get:function(){calls.push(0);calls.push(sample.join());return 14n;}});Object.defineProperty(obj,1,{get:function(){calls.push(1);calls.push(sample.join());return 22n;}});Object.defineProperty(obj,2,{get:function(){throw new Test262Error('unused');}});sample.set(obj,1);assert(compareArray(sample,[0n,14n,22n]),'seen');assert(compareArray(calls,[0,\"0,0,0\",1,\"0,14,0\"]),'seen');},null,null,[\"immutable\"]);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedSetEffects.order_big

theorem rollback : probe false "testWithTypedArrayConstructors(function(TA,makeCtorArg){var obj={length:3,\"0\":16,\"2\":4};Object.defineProperty(obj,\"1\",{get:function(){throw new Test262Error();}});var sample=new TA(makeCtorArg([3,4,5]));assert.throws(Test262Error,function(){sample.set(obj);});assert(compareArray(sample,[3,4,5]),'seen');},null,null,[\"immutable\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSetEffects.rollback

theorem read_ahead : probe false "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var obj={length:3,\"0\":16n,\"1\":{valueOf:function(){throw new Test262Error();}},\"2\":4n};var sample=new TA(makeCtorArg([3n,4n,5n]));assert.throws(Test262Error,function(){sample.set(obj);});assert(compareArray(sample,[16n,4n,4n]),'seen');},null,null,[\"immutable\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSetEffects.read_ahead

theorem coercion_class : probe false "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var obj={length:3,\"0\":16n,\"1\":Symbol('1'),\"2\":4n};var sample=new TA(makeCtorArg([3n,4n,5n]));assert.throws(Test262Error,function(){sample.set(obj);});assert(compareArray(sample,[16n,4n,5n]),'seen');},null,null,[\"immutable\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSetEffects.coercion_class

theorem cache : probe false "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg(3));var obj={length:3,\"1\":4,\"2\":7};Object.defineProperty(obj,0,{get:function(){obj[2]=6;obj[1]=13;return 12;}});sample.set(obj);assert(compareArray(sample,[12,4,7]),'seen');},null,null,[\"immutable\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSetEffects.cache

theorem stale : probe false "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg(3));var calls=[];var obj={length:2};Object.defineProperty(obj,0,{get:function(){calls.push(0);calls.push(sample.join());return 14;}});Object.defineProperty(obj,1,{get:function(){calls.push(1);calls.push(sample.join());return 22;}});Object.defineProperty(obj,2,{get:function(){throw new Test262Error('unused');}});sample.set(obj,1);assert(compareArray(sample,[0,14,22]),'seen');assert(compareArray(calls,[0,\"0,0,0\",1,\"0,0,0\"]),'seen');},null,null,[\"immutable\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSetEffects.stale

theorem asi : probe false "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg(3));var obj={length:3,\"1\":4,\"2\":7};Object.defineProperty(obj,0,{get:function(){obj[2]=6;obj[1]=13;return\n12;}});sample.set(obj);assert(compareArray(sample,[12,13,6]),'seen');},null,null,[\"immutable\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSetEffects.asi

theorem late : probe true "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([7,9,6]));var obj={length:3,\"0\":14};Object.defineProperty(obj,1,{get:function(){$DETACHBUFFER(sample.buffer);}});let get2Called=false;Object.defineProperty(obj,2,{get:function(){get2Called=true;return 31;}});sample.set(obj);assert.sameValue(true,get2Called);assert.sameValue(0,sample.byteLength);assert.sameValue(0,sample.byteOffset);assert.sameValue(0,sample.length);},null,null,[\"immutable\"]);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedSetEffects.late

theorem detached_length : probe true "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([7,9,6]));var obj={length:3,\"0\":14};Object.defineProperty(obj,1,{get:function(){$DETACHBUFFER(sample.buffer);}});let get2Called=false;Object.defineProperty(obj,2,{get:function(){get2Called=true;return 31;}});sample.set(obj);assert.sameValue(true,get2Called);assert.sameValue(0,sample.byteLength);assert.sameValue(0,sample.byteOffset);assert.sameValue(3,sample.length);},null,null,[\"immutable\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSetEffects.detached_length

theorem skip : probe true "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([7,9,6]));var obj={length:3,\"0\":14};Object.defineProperty(obj,1,{get:function(){$DETACHBUFFER(sample.buffer);}});let get2Called=false;Object.defineProperty(obj,2,{get:function(){get2Called=true;return 31;}});sample.set(obj);assert.sameValue(false,get2Called);assert.sameValue(0,sample.byteLength);assert.sameValue(0,sample.byteOffset);assert.sameValue(0,sample.length);},null,null,[\"immutable\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSetEffects.skip

theorem after_conversion : probe true "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([7,9,6]));var obj={length:3,\"0\":14};Object.defineProperty(obj,1,{get:function(){$DETACHBUFFER(sample.buffer);}});let get2Called=false;Object.defineProperty(obj,2,{get:function(){get2Called=true;return 31n;}});sample.set(obj);assert.sameValue(true,get2Called);assert.sameValue(0,sample.byteLength);assert.sameValue(0,sample.byteOffset);assert.sameValue(0,sample.length);},null,null,[\"immutable\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSetEffects.after_conversion

theorem missing_host : probe false "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([7,9,6]));var obj={length:3,\"0\":14};Object.defineProperty(obj,1,{get:function(){$DETACHBUFFER(sample.buffer);}});let get2Called=false;Object.defineProperty(obj,2,{get:function(){get2Called=true;return 31;}});sample.set(obj);assert.sameValue(true,get2Called);assert.sameValue(0,sample.byteLength);assert.sameValue(0,sample.byteOffset);assert.sameValue(0,sample.length);},null,null,[\"immutable\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSetEffects.missing_host
end JsProof.Test262.TypedSetEffects
