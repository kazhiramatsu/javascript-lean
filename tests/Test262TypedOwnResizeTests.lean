import Test262TypedOwnResize
import Test262Reflexivity

/-!
Ordered checks, preserved state on failure and parser controls.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedOwnResize
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrays.Keys (plan emit)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayIndex (Snapshot)
open IteratorResize (Region)
open Resizable (Block)
open KeyedTable.Read (take word datum text Reader)
open TypedCallback (Parts)
open TypedCallback.Read (binding same finish nat)
open Assignments (ascii)

set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096


#print axioms JsProof.Test262.TypedOwnResize.lexAll
#print axioms JsProof.Test262.TypedOwnResize.parse
#print axioms JsProof.Test262.TypedOwnResize.verify
#print axioms JsProof.Test262.TypedOwnResize.Projection.finite
#print axioms JsProof.Test262.TypedOwnResize.Projection.joins
#print axioms JsProof.Test262.TypedOwnResize.membership
#print axioms JsProof.Test262.TypedOwnResize.observed
#print axioms JsProof.Test262.TypedOwnResize.bounded
#print axioms JsProof.Test262.TypedOwnResize.checked
#print axioms JsProof.Test262.TypedOwnResize.runs
#print axioms JsProof.Test262.TypedOwnResize.started
#print axioms JsProof.Test262.TypedOwnResize.verified
#print axioms JsProof.Test262.TypedOwnResize.passBoth

def probeScript (s : String) :=
  match lexAll s with
  | .ok ts => (parse ts).any verify
  | _ => false

theorem regrowth : probeScript "assert.sameValue(typeof ArrayBuffer.prototype.resize,'function');testWithTypedArrayConstructors(function(TA){var BPE=TA.BYTES_PER_ELEMENT;var ab=new ArrayBuffer(BPE*4,{maxByteLength:BPE*5});var array=new TA(ab,BPE);var expected='0,1,2';assert.sameValue(Reflect.ownKeys(array).join(','),expected);try{ab.resize(0);expected='';} catch(_){}assert.sameValue(Reflect.ownKeys(array).join(','),expected);try{ab.resize(BPE*4);expected='0,1,2';} catch(_){}assert.sameValue(Reflect.ownKeys(array).join(','),expected);try{ab.resize(BPE*3);expected='0,1';} catch(_){}assert.sameValue(Reflect.ownKeys(array).join(','),expected);try{ab.resize(BPE*2);expected='0';} catch(_){}assert.sameValue(Reflect.ownKeys(array).join(','),expected);},null,['passthrough']);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedOwnResize.regrowth

theorem observeFailure : probeScript "assert.sameValue(typeof ArrayBuffer.prototype.resize,'function');function inspect(array){return [Reflect.has(array,0),Reflect.has(array,1),Reflect.has(array,2),Reflect.has(array,3),Reflect.has(array,4)].join(',');}testWithTypedArrayConstructors(function(TA){var BPE=TA.BYTES_PER_ELEMENT;var ab=new ArrayBuffer(BPE*4,{maxByteLength:BPE*5});var array=new TA(ab,BPE,2);assert.sameValue(inspect(array),'true,true,false,false,false');try{ab.resize(BPE*3);}catch(_){}assert.sameValue(inspect(array),'true,true,false,false,false');try{ab.resize(BPE*4);}catch(_){}assert.sameValue(inspect(array),'true,true,false,false,false');var expected;try{ab.resize(BPE);expected='false,false,false,false,false';}catch(_){expected='true,true,false,false,false';}assert.sameValue(inspect(array), expected);},null,['passthrough']);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedOwnResize.observeFailure

theorem incorrectCatch : probeScript "assert.sameValue(typeof ArrayBuffer.prototype.resize,'function');function inspect(array){return [Reflect.has(array,0),Reflect.has(array,1),Reflect.has(array,2),Reflect.has(array,3),Reflect.has(array,4)].join(',');}testWithTypedArrayConstructors(function(TA){var BPE=TA.BYTES_PER_ELEMENT;var ab=new ArrayBuffer(BPE*4,{maxByteLength:BPE*5});var array=new TA(ab,BPE,2);assert.sameValue(inspect(array),'true,true,false,false,false');try{ab.resize(BPE*3);}catch(_){}assert.sameValue(inspect(array),'true,true,false,false,false');try{ab.resize(BPE*4);}catch(_){}assert.sameValue(inspect(array),'true,true,false,false,false');var expected;try{ab.resize(BPE);expected='false,false,false,false,false';}catch(_){expected='false,true,false,false,false';}assert.sameValue(inspect(array), expected);},null,['passthrough']);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedOwnResize.incorrectCatch

theorem returnBreak : probeScript "assert.sameValue(typeof ArrayBuffer.prototype.resize,'function');function inspect(array){return /*\n*/ [Reflect.has(array,0),Reflect.has(array,1),Reflect.has(array,2),Reflect.has(array,3),Reflect.has(array,4)].join(',');}testWithTypedArrayConstructors(function(TA){var BPE=TA.BYTES_PER_ELEMENT;var ab=new ArrayBuffer(BPE*4,{maxByteLength:BPE*5});var array=new TA(ab,BPE,2);assert.sameValue(inspect(array),'true,true,false,false,false');try{ab.resize(BPE*3);}catch(_){}assert.sameValue(inspect(array),'true,true,false,false,false');try{ab.resize(BPE*4);}catch(_){}assert.sameValue(inspect(array),'true,true,false,false,false');var expected;try{ab.resize(BPE);expected='false,false,false,false,false';}catch(_){expected='true,true,false,false,false';}assert.sameValue(inspect(array), expected);},null,['passthrough']);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedOwnResize.returnBreak

theorem wrongWindow : probeScript "assert.sameValue(typeof ArrayBuffer.prototype.resize,'function');testWithTypedArrayConstructors(function(TA){var BPE=TA.BYTES_PER_ELEMENT;var ab=new ArrayBuffer(BPE*4,{maxByteLength:BPE*5});var array=new TA(ab,BPE);var expected='0,1,2';assert.sameValue(Reflect.ownKeys(array).join(','),expected);try{ab.resize(0);expected='';} catch(_){}assert.sameValue(Reflect.ownKeys(array).join(','),expected);try{ab.resize(BPE*4);expected='0,1,2';} catch(_){}assert.sameValue(Reflect.ownKeys(array).join(','),expected);try{ab.resize(BPE*3);expected='0,1';} catch(_){}assert.sameValue(Reflect.ownKeys(array).join(','),expected);try{ab.resize(BPE*3);expected='0';} catch(_){}assert.sameValue(Reflect.ownKeys(array).join(','),expected);},null,['passthrough']);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedOwnResize.wrongWindow
end JsProof.Test262.TypedOwnResize
