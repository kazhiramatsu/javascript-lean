import Test262TypedInputCells
import Test262Reflexivity

/-!
Ordered checks, preserved state on failure and parser controls.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedInputCells
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises simple same finish nat increment)
open TypedCtorProto.Read (ending)
open TypedCtorBuffer.Read (thrower)
open TypedArrays.Static (Frame Phase End)
open TypedArrays.ObjectInput (Constructs evaluate Compatible)
open Assign (lengthKey indexKey)
open TypedStaticGate (iteratorKey ordinary errorObject)
open TypedStaticGate.Id (typed customProto src iter getter record openIt next)
open TypedInput (request)
open ByteConversions (Column)
open TypedStaticStore (Committed commit)
open TypedColumn (normalize lane)
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096


#print axioms JsProof.Test262.TypedInputCells.lexAll
#print axioms JsProof.Test262.TypedInputCells.parse
#print axioms JsProof.Test262.TypedInputCells.verify
#print axioms JsProof.Test262.TypedInputCells.Place.size
#print axioms JsProof.Test262.TypedInputCells.compatible
#print axioms JsProof.Test262.TypedInputCells.seeded
#print axioms JsProof.Test262.TypedInputCells.prepared
#print axioms JsProof.Test262.TypedInputCells.caught
#print axioms JsProof.Test262.TypedInputCells.hole_or_zero
#print axioms JsProof.Test262.TypedInputCells.normalized
#print axioms JsProof.Test262.TypedInputCells.stored
#print axioms JsProof.Test262.TypedInputCells.member
#print axioms JsProof.Test262.TypedInputCells.verified
#print axioms JsProof.Test262.TypedInputCells.passBoth

#print axioms JsProof.Objects.TypedArrays.ObjectInput.Compatible.step
#print axioms JsProof.Objects.TypedArrays.ObjectInput.Compatible.execution
#print axioms JsProof.Objects.TypedArrays.ObjectInput.Compatible.construction

def probe (s : String) :=
  match lexAll s with
  | .ok ts => (parse ts).any verify
  | _ => false

theorem numeric : probe "var obj={'2':{valueOf(){throw new Test262Error();}},length:3};testWithTypedArrayConstructors(function(TA){assert.throws(Test262Error,function(){new TA(obj);},'ex');},null,['passthrough']);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedInputCells.numeric

theorem symbol : probe "var obj={'2':Symbol('1'),length:3};testWithTypedArrayConstructors(function(TA){assert.throws(TypeError,function(){new TA(obj);},'ex');},null,['passthrough']);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedInputCells.symbol

theorem firstHole : probe "var obj={length:3};Object.defineProperty(obj,'2',{get(){throw new Test262Error();}});testWithBigIntTypedArrayConstructors(function(TA){assert.throws(TypeError,function(){new TA(obj);},'ex');},null,['passthrough']);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedInputCells.firstHole

theorem readFirst : probe "var obj={length:3};Object.defineProperty(obj,'2',{get(){throw new Test262Error();}});testWithBigIntTypedArrayConstructors(function(TA){assert.throws(Test262Error,function(){new TA(obj);},'ex');},null,['passthrough']);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedInputCells.readFirst

theorem seededGetter : probe "var obj={length:3};Object.defineProperty(obj,'2',{get(){throw new Test262Error();}});testWithBigIntTypedArrayConstructors(function(TA){obj[0]=0n;obj[1]=0n;assert.throws(Test262Error,function(){new TA(obj);},'ex');},null,['passthrough']);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedInputCells.seededGetter

theorem seededHook : probe "var obj={'2':{valueOf(){throw new Test262Error();}},length:3};testWithBigIntTypedArrayConstructors(function(TA){obj[0]=0n;obj[1]=0n;assert.throws(Test262Error,function(){new TA(obj);},'ex');},null,['passthrough']);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedInputCells.seededHook

theorem seedError : probe "var obj={'2':Symbol('1'),length:3};testWithBigIntTypedArrayConstructors(function(TA){obj[0]=0n;obj[1]=0n;assert.throws(Test262Error,function(){new TA(obj);},'ex');},null,['passthrough']);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedInputCells.seedError

theorem invalidKey : probe "var obj={'3':{valueOf(){throw new Test262Error();}},length:3};testWithTypedArrayConstructors(function(TA){assert.throws(Test262Error,function(){new TA(obj);},'ex');},null,['passthrough']);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedInputCells.invalidKey

theorem short : probe "var obj={length:2};Object.defineProperty(obj,'2',{get(){throw new Test262Error();}});testWithTypedArrayConstructors(function(TA){assert.throws(Test262Error,function(){new TA(obj);},'ex');},null,['passthrough']);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedInputCells.short
end JsProof.Test262.TypedInputCells
