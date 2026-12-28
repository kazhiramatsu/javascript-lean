import Test262TypedStaticMap
import Test262Reflexivity

/-!
Case-sensitive mode checks and assignment observations.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedStaticMap
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open TypedArrayFamily (Family Factory Features Visits)
open KeyedTable.Read (take word datum Reader)
open TypedCallback (Parts)
open TypedCallback.Read (binding same finish nat)
open TypedCtorProto.Read (ending)
open TypedArrays.Static (Context Ops Runs run End Compatible)
open TypedArrays.Species (number)
open TypedStaticValues (State Memory Source Batch mapId Supported allocated Views)
open TypedStaticGate (ordinary)
open TypedArrayStates (targetId target)
open Assign (lengthKey indexKey)
open Iteration.Indexed (read)

set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.TypedStaticMap.lexAll
#print axioms JsProof.Test262.TypedStaticMap.parse
#print axioms JsProof.Test262.TypedStaticMap.verify
#print axioms JsProof.Test262.TypedStaticMap.verifyMode
#print axioms JsProof.Test262.TypedStaticMap.compatible
#print axioms JsProof.Test262.TypedStaticMap.lookup
#print axioms JsProof.Test262.TypedStaticMap.identities
#print axioms JsProof.Test262.TypedStaticMap.binding
#print axioms JsProof.Test262.TypedStaticMap.called
#print axioms JsProof.Test262.TypedStaticMap.applied
#print axioms JsProof.Test262.TypedStaticMap.observed
#print axioms JsProof.Test262.TypedStaticMap.observations
#print axioms JsProof.Test262.TypedStaticMap.verified
#print axioms JsProof.Test262.TypedStaticMap.passOne
#print axioms JsProof.Test262.TypedStaticMap.passBoth

def sample (mode : Bool) (s : String) :=
  match lexAll s with
  | .ok ts => (parse ts).any (verifyMode mode)
  | _ => false

theorem unit_arguments : sample true "var source=[3,2];testWithTypedArrayConstructors(function(TA){var results=[];var mapfn=function(kValue,k){results.push({kValue:kValue,k:k,argsLength:arguments.length});};TA.from(source,mapfn);assert.sameValue(results.length,2);assert.sameValue(results[0].kValue,3);assert.sameValue(results[0].k,0);assert.sameValue(results[0].argsLength,2);assert.sameValue(results[1].kValue,2);assert.sameValue(results[1].k,1);assert.sameValue(results[1].argsLength,2);},null,[\"passthrough\"]);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedStaticMap.unit_arguments

theorem unit_receiver : sample false "var thisArg={};testWithBigIntTypedArrayConstructors(function(TA){var results=[];var mapfn=function(){results.push(this);return 0n;};TA.from([-3,12],mapfn,thisArg);assert.sameValue(results.length,2);assert.sameValue(results[0],thisArg);assert.sameValue(results[1],thisArg);},null,[\"passthrough\"]);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedStaticMap.unit_receiver

theorem unit_global : sample false "var global=this;testWithBigIntTypedArrayConstructors(function(TA){var results=[];var mapfn=function(x){results.push(this);return x;};TA.from([-3n,12n],mapfn);assert.sameValue(results.length,2);assert.sameValue(results[0],global);assert.sameValue(results[1],global);},null,[\"passthrough\"]);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedStaticMap.unit_global

theorem unit_strict : sample true "testWithBigIntTypedArrayConstructors(function(TA){var results=[];var mapfn=function(){results.push(this);return 0n;};TA.from([-3,12],mapfn);assert.sameValue(results.length,2);assert.sameValue(results[0],undefined);assert.sameValue(results[1],undefined);},null,[\"passthrough\"]);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedStaticMap.unit_strict

theorem unit_wrongGlobal : sample true "var global=this;testWithBigIntTypedArrayConstructors(function(TA){var results=[];var mapfn=function(x){results.push(this);return x;};TA.from([-3n,12n],mapfn);assert.sameValue(results.length,2);assert.sameValue(results[0],global);assert.sameValue(results[1],global);},null,[\"passthrough\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedStaticMap.unit_wrongGlobal

theorem unit_wrongStrict : sample false "testWithBigIntTypedArrayConstructors(function(TA){var results=[];var mapfn=function(){results.push(this);return 0n;};TA.from([-3,12],mapfn);assert.sameValue(results.length,2);assert.sameValue(results[0],undefined);assert.sameValue(results[1],undefined);},null,[\"passthrough\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedStaticMap.unit_wrongStrict

theorem unit_wrongCall : sample true "var thisArg={};testWithBigIntTypedArrayConstructors(function(TA){var results=[];var mapfn=function(){results.push(this);return 0n;};TA.from([-3,12],mapfn);assert.sameValue(results.length,2);assert.sameValue(results[0],thisArg);assert.sameValue(results[1],thisArg);},null,[\"passthrough\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedStaticMap.unit_wrongCall

theorem unit_wrongArity : sample false "var source=[3,2];testWithTypedArrayConstructors(function(TA){var results=[];var mapfn=function(kValue,k){results.push({kValue:kValue,k:k,argsLength:arguments.length});};TA.from(source,mapfn);assert.sameValue(results.length,2);assert.sameValue(results[0].kValue,3);assert.sameValue(results[0].k,0);assert.sameValue(results[0].argsLength,1);assert.sameValue(results[1].kValue,2);assert.sameValue(results[1].k,1);assert.sameValue(results[1].argsLength,2);},null,[\"passthrough\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedStaticMap.unit_wrongArity

theorem unit_wrongValue : sample true "var source=[3,2];testWithTypedArrayConstructors(function(TA){var results=[];var mapfn=function(kValue,k){results.push({kValue:kValue,k:k,argsLength:arguments.length});};TA.from(source,mapfn);assert.sameValue(results.length,2);assert.sameValue(results[0].kValue,1);assert.sameValue(results[0].k,0);assert.sameValue(results[0].argsLength,2);assert.sameValue(results[1].kValue,2);assert.sameValue(results[1].k,1);assert.sameValue(results[1].argsLength,2);},null,[\"passthrough\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedStaticMap.unit_wrongValue

theorem unit_wrongIndex : sample true "var source=[3,2];testWithTypedArrayConstructors(function(TA){var results=[];var mapfn=function(kValue,k){results.push({kValue:kValue,k:k,argsLength:arguments.length});};TA.from(source,mapfn);assert.sameValue(results.length,2);assert.sameValue(results[0].kValue,3);assert.sameValue(results[0].k,0);assert.sameValue(results[0].argsLength,2);assert.sameValue(results[1].kValue,2);assert.sameValue(results[1].k,0);assert.sameValue(results[1].argsLength,2);},null,[\"passthrough\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedStaticMap.unit_wrongIndex

theorem unit_wrongLength : sample true "var source=[3,2];testWithTypedArrayConstructors(function(TA){var results=[];var mapfn=function(kValue,k){results.push({kValue:kValue,k:k,argsLength:arguments.length});};TA.from(source,mapfn);assert.sameValue(results.length,0);assert.sameValue(results[0].kValue,3);assert.sameValue(results[0].k,0);assert.sameValue(results[0].argsLength,2);assert.sameValue(results[1].kValue,2);assert.sameValue(results[1].k,1);assert.sameValue(results[1].argsLength,2);},null,[\"passthrough\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedStaticMap.unit_wrongLength

theorem unit_badBind : sample false "var source=[3,2];testWithTypedArrayConstructors(function(TA){var results=[];var mapfn=function(kValue,k){results.push({kValue:k,k:k,argsLength:arguments.length});};TA.from(source,mapfn);assert.sameValue(results.length,2);assert.sameValue(results[0].kValue,3);assert.sameValue(results[0].k,0);assert.sameValue(results[0].argsLength,2);assert.sameValue(results[1].kValue,2);assert.sameValue(results[1].k,1);assert.sameValue(results[1].argsLength,2);},null,[\"passthrough\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedStaticMap.unit_badBind

theorem unit_line : sample false "var global=this;testWithBigIntTypedArrayConstructors(function(TA){var results=[];var mapfn=function(x){results.push(this);return\nx;};TA.from([-3n,12n],mapfn);assert.sameValue(results.length,2);assert.sameValue(results[0],global);assert.sameValue(results[1],global);},null,[\"passthrough\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedStaticMap.unit_line

theorem unit_bigType : sample true "testWithBigIntTypedArrayConstructors(function(TA){var results=[];var mapfn=function(){results.push(this);};TA.from([-3,12],mapfn);assert.sameValue(results.length,2);assert.sameValue(results[0],undefined);assert.sameValue(results[1],undefined);},null,[\"passthrough\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedStaticMap.unit_bigType
end JsProof.Test262.TypedStaticMap
