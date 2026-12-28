import Test262TypedCtorRealm
import Test262Reflexivity

/-!
Independent target and expectation parsing, content type checks and the one-realm gate.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCtorProto
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Features Visits)
open KeyedTable.Read (take word text Reader Atom)
open Assignments (ascii)
open TypedCallback.Read (binding raises simple same finish)
open ConstructorRealm (protoKey Realm)
open TypedArrays.Construction (Argument Geometry Constructs)

set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.TypedCtorProto.lexAll
#print axioms JsProof.Test262.TypedCtorProto.parse
#print axioms JsProof.Test262.TypedCtorProto.verify
#print axioms JsProof.Test262.TypedCtorProto.Target.setup
#print axioms JsProof.Test262.TypedCtorProto.ready
#print axioms JsProof.Test262.TypedCtorProto.Target.selected
#print axioms JsProof.Test262.TypedCtorProto.failure
#print axioms JsProof.Test262.TypedCtorProto.source_ready
#print axioms JsProof.Test262.TypedCtorProto.fixed_backing
#print axioms JsProof.Test262.TypedCtorProto.Input.prepared
#print axioms JsProof.Test262.TypedCtorProto.readBack
#print axioms JsProof.Test262.TypedCtorProto.fresh_copy
#print axioms JsProof.Test262.TypedCtorProto.shared_buffer
#print axioms JsProof.Test262.TypedCtorProto.ctor_iff
#print axioms JsProof.Test262.TypedCtorProto.observed_iff
#print axioms JsProof.Test262.TypedCtorProto.verified
#print axioms JsProof.Test262.TypedCtorProto.both
#print axioms JsProof.Test262.TypedCtorProto.passBoth
#print axioms JsProof.Objects.TypedArrays.Construction.prepared_iff
#print axioms JsProof.Objects.TypedArrays.Construction.initialized_iff
#print axioms JsProof.Objects.TypedArrays.Construction.Geometry.live
#print axioms JsProof.Objects.TypedArrays.Construction.Geometry.present
#print axioms JsProof.Objects.TypedArrays.Construction.finished_iff
#print axioms JsProof.Objects.TypedArrays.Construction.run_iff
#print axioms JsProof.Objects.TypedArrays.Construction.no_target
#print axioms JsProof.Objects.TypedArrays.Construction.interrupted
#print axioms JsProof.Objects.TypedArrays.Construction.unique
#print axioms JsProof.Test262.TypedCtorRealm.passBoth

def sample (realm : Bool) (s : String) :=
  match lexAll s with
  | .ok ts => (parse ts).any (check realm)
  | _ => false

theorem custom : sample false "function newTarget(){} var proto={};newTarget.prototype=proto;testWithTypedArrayConstructors(function(TA){var ta=Reflect.construct(TA,[5],newTarget);assert.sameValue(ta.constructor,Object,'ctor');assert.sameValue(Object.getPrototypeOf(ta),proto,'prototype');},null,['passthrough']);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedCtorProto.custom

theorem nullDefault : sample false "function newTarget(){} newTarget.prototype=null;var o=[];testWithTypedArrayConstructors(function(TA){var ta=Reflect.construct(TA,[o],newTarget);assert.sameValue(ta.constructor,TA,'ctor');assert.sameValue(Object.getPrototypeOf(ta),TA.prototype,'prototype');},null,['passthrough']);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedCtorProto.nullDefault

theorem foreign : sample true "var other=$262.createRealm().global;var C=new other.Function();C.prototype=null;testWithBigIntTypedArrayConstructors(function(TA){var ta=Reflect.construct(TA,[new ArrayBuffer(16)],C);assert.sameValue(Object.getPrototypeOf(ta),other[TA.name].prototype,'prototype');},null,['passthrough']);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedCtorProto.foreign

theorem remoteGuard : sample false "var other=$262.createRealm().global;var C=new other.Function();C.prototype=null;testWithBigIntTypedArrayConstructors(function(TA){var ta=Reflect.construct(TA,[new ArrayBuffer(16)],C);assert.sameValue(Object.getPrototypeOf(ta),other[TA.name].prototype,'prototype');},null,['passthrough']);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedCtorProto.remoteGuard

theorem localGuard : sample true "function newTarget(){} newTarget.prototype=null;testWithTypedArrayConstructors(function(TA){var ta=Reflect.construct(TA,[new TA()],newTarget);assert.sameValue(ta.constructor,TA,'ctor');assert.sameValue(Object.getPrototypeOf(ta),TA.prototype,'prototype');},null,['passthrough']);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedCtorProto.localGuard

theorem wrongRealm : sample true "var other=$262.createRealm().global;var C=new other.Function();C.prototype=null;testWithTypedArrayConstructors(function(TA){var ta=Reflect.construct(TA,[{}],C);assert.sameValue(Object.getPrototypeOf(ta),TA.prototype,'prototype');},null,['passthrough']);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedCtorProto.wrongRealm

theorem getterFirst : sample false "var newTarget=function(){}.bind(null); Object.defineProperty(newTarget,'prototype',{get(){throw new Test262Error();}});var sample=new BigInt64Array(5);testWithTypedArrayConstructors(function(TA){assert.throws(Test262Error,function(){Reflect.construct(TA,[sample],newTarget);},'getter');},null,['passthrough']);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedCtorProto.getterFirst

theorem abruptASI : sample false "var newTarget=function(){}.bind(null); Object.defineProperty(newTarget,'prototype',{get(){throw\nnew Test262Error();}});var sample=new BigInt64Array(5);testWithTypedArrayConstructors(function(TA){assert.throws(Test262Error,function(){Reflect.construct(TA,[sample],newTarget);},'getter');},null,['passthrough']);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedCtorProto.abruptASI

theorem boundAbsent : sample false "var newTarget=function(){}; Object.defineProperty(newTarget,'prototype',{get(){throw new Test262Error();}});var sample=new BigInt64Array(5);testWithTypedArrayConstructors(function(TA){assert.throws(Test262Error,function(){Reflect.construct(TA,[sample],newTarget);},'getter');},null,['passthrough']);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedCtorProto.boundAbsent

theorem wrongCtor : sample false "function newTarget(){} var proto={};newTarget.prototype=proto;testWithTypedArrayConstructors(function(TA){var ta=Reflect.construct(TA,[0],newTarget);assert.sameValue(ta.constructor,TA,'ctor');assert.sameValue(Object.getPrototypeOf(ta),proto,'prototype');},null,['passthrough']);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedCtorProto.wrongCtor

theorem mismatch : sample false "function newTarget(){} newTarget.prototype=null;var sample=new BigInt64Array(2);testWithTypedArrayConstructors(function(TA){var ta=Reflect.construct(TA,[sample],newTarget);assert.sameValue(ta.constructor,TA,'ctor');assert.sameValue(Object.getPrototypeOf(ta),TA.prototype,'prototype');},null,['passthrough']);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedCtorProto.mismatch

theorem short : sample false "var buffer=new ArrayBuffer(3);function newTarget(){} newTarget.prototype=null;testWithTypedArrayConstructors(function(TA){var ta=Reflect.construct(TA,[buffer],newTarget);assert.sameValue(ta.constructor,TA,'ctor');assert.sameValue(Object.getPrototypeOf(ta),TA.prototype,'prototype');},null,['passthrough']);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedCtorProto.short

theorem aligned : sample false "var buffer=new ArrayBuffer(16);function newTarget(){} var proto={};newTarget.prototype=proto;testWithBigIntTypedArrayConstructors(function(TA){var ta=Reflect.construct(TA,[buffer],newTarget);assert.sameValue(ta.constructor,Object,'ctor');assert.sameValue(Object.getPrototypeOf(ta),proto,'prototype');},null,['passthrough']);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedCtorProto.aligned

theorem missingName : sample false "function newTarget(){} newTarget.prototype=null;testWithTypedArrayConstructors(function(TA){var ta=Reflect.construct(TA,[sample],newTarget);assert.sameValue(ta.constructor,TA,'ctor');assert.sameValue(Object.getPrototypeOf(ta),TA.prototype,'prototype');},null,['passthrough']);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedCtorProto.missingName

theorem wrongBinding : sample false "function newTarget(){} newTarget.prototype=null;var o=[];testWithTypedArrayConstructors(function(TA){var ta=Reflect.construct(TA,[sample],newTarget);assert.sameValue(ta.constructor,TA,'ctor');assert.sameValue(Object.getPrototypeOf(ta),TA.prototype,'prototype');},null,['passthrough']);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedCtorProto.wrongBinding

theorem iterand : sample false "function newTarget(){} newTarget.prototype=null;var sample=new Int8Array(5);testWithTypedArrayConstructors(function(TA){var ta=Reflect.construct(TA,[sample],newTarget);assert.sameValue(ta.constructor,TA,'ctor');assert.sameValue(Object.getPrototypeOf(ta),TA.prototype,'prototype');},null,['passthrough']);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedCtorProto.iterand

theorem trailing : sample false "function newTarget(){} var proto={};newTarget.prototype=proto;testWithTypedArrayConstructors(function(TA){var ta=Reflect.construct(TA,[1],newTarget);assert.sameValue(ta.constructor,Object,'ctor');assert.sameValue(Object.getPrototypeOf(ta),proto,'prototype');},null,['passthrough']);x;" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedCtorProto.trailing

theorem sameGeometry : sample false "var buffer=new SharedArrayBuffer(16);function newTarget(){} var proto={};newTarget.prototype=proto;testWithBigIntTypedArrayConstructors(function(TA){var ta=Reflect.construct(TA,[buffer],newTarget);assert.sameValue(ta.constructor,Object,'ctor');assert.sameValue(Object.getPrototypeOf(ta),proto,'prototype');},null,['passthrough']);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedCtorProto.sameGeometry

theorem otherFixed : sample true "var other=$262.createRealm().global;var C=new other.Function();C.prototype=null;testWithBigIntTypedArrayConstructors(function(TA){var ta=Reflect.construct(TA,[new SharedArrayBuffer(16)],C);assert.sameValue(Object.getPrototypeOf(ta),other[TA.name].prototype,'prototype');},null,['passthrough']);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedCtorProto.otherFixed

theorem misaligned : sample false "var buffer=new SharedArrayBuffer(3);function newTarget(){} newTarget.prototype=null;testWithTypedArrayConstructors(function(TA){var ta=Reflect.construct(TA,[buffer],newTarget);assert.sameValue(ta.constructor,TA,'ctor');assert.sameValue(Object.getPrototypeOf(ta),TA.prototype,'prototype');},null,['passthrough']);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedCtorProto.misaligned

theorem foreignInvalid : sample true "var other=$262.createRealm().global;var C=new other.Function();C.prototype=null;testWithBigIntTypedArrayConstructors(function(TA){var ta=Reflect.construct(TA,[new SharedArrayBuffer(9)],C);assert.sameValue(Object.getPrototypeOf(ta),other[TA.name].prototype,'prototype');},null,['passthrough']);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedCtorProto.foreignInvalid
end JsProof.Test262.TypedCtorProto
