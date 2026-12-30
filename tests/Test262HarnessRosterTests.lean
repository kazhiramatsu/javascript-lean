import Test262HarnessRoster
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.HarnessRoster.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved
example : count .float16 (order false [.array,.passthrough]) = 0 := by kernel_rfl
example : count .float16 (order true [.array,.passthrough]) = 2 := by kernel_rfl
example : (order true (TypedArrayFamily.Features.factories ⟨true,true,true⟩)).length = 90 := by kernel_rfl
example : inspect "assert(typeof TypedArray==='function');\nassert.sameValue(TypedArray,Object.getPrototypeOf(Uint8Array));\nvar hasFloat16Array=typeof Float16Array!=='undefined';\nvar expectCtors=[Float64Array,Float32Array,hasFloat16Array?Float16Array:undefined,Int32Array,Int16Array,Int8Array,Uint32Array,Uint16Array,Uint8Array,Uint8ClampedArray];\nif(!hasFloat16Array)expectCtors.splice(2,1);\nassert.compareArray(typedArrayConstructors,expectCtors,'types');\nvar callCounts={};var totalCallCount=0;\ntestWithTypedArrayConstructors(function(TA,makeCtorArg){var name=TA.name;callCounts[name]=(callCounts[name]||0)+1;totalCallCount++;});\nassert(totalCallCount>typedArrayConstructors.length,'more');\nvar expectEachCallCount=totalCallCount / /*number of types*/ typedArrayConstructors.length;\nfor(var i=0;i<typedArrayConstructors.length;i++){var name=typedArrayConstructors[i].name;assert.sameValue(callCounts[name],expectEachCallCount,name+' visits');}" = some true := by kernel_rfl
example : inspect "assert(typeof TypedArray==='function');\nassert.sameValue(TypedArray,Object.getPrototypeOf(Uint8Array));\nvar hasFloat16Array=typeof Float16Array!=='undefined';\nvar expectCtors=[Float64Array,Float32Array,hasFloat16Array?Float16Array:undefined,Int32Array,Int16Array,Int8Array,Uint32Array,Uint16Array,Uint8Array,Uint8ClampedArray];\nif(!hasFloat16Array)expectCtors.splice(1,1);\nassert.compareArray(typedArrayConstructors,expectCtors,'types');\nvar callCounts={};var totalCallCount=0;\ntestWithTypedArrayConstructors(function(TA,makeCtorArg){var name=TA.name;callCounts[name]=(callCounts[name]||0)+1;totalCallCount++;});\nassert(totalCallCount>typedArrayConstructors.length,'more');\nvar expectEachCallCount=totalCallCount / /*number of types*/ typedArrayConstructors.length;\nfor(var i=0;i<typedArrayConstructors.length;i++){var name=typedArrayConstructors[i].name;assert.sameValue(callCounts[name],expectEachCallCount,name+' visits');}" = some false := by kernel_rfl
example : inspect "assert(typeof TypedArray==='function');\nassert.sameValue(TypedArray,Object.getPrototypeOf(Uint8Array));\nvar hasFloat16Array=typeof Float16Array!=='undefined';\nvar expectCtors=[Float64Array,Float32Array,hasFloat16Array?Float16Array:undefined,Int32Array,Int8Array,Int16Array,Uint32Array,Uint16Array,Uint8Array,Uint8ClampedArray];\nif(!hasFloat16Array)expectCtors.splice(2,1);\nassert.compareArray(typedArrayConstructors,expectCtors,'types');\nvar callCounts={};var totalCallCount=0;\ntestWithTypedArrayConstructors(function(TA,makeCtorArg){var name=TA.name;callCounts[name]=(callCounts[name]||0)+1;totalCallCount++;});\nassert(totalCallCount>typedArrayConstructors.length,'more');\nvar expectEachCallCount=totalCallCount / /*number of types*/ typedArrayConstructors.length;\nfor(var i=0;i<typedArrayConstructors.length;i++){var name=typedArrayConstructors[i].name;assert.sameValue(callCounts[name],expectEachCallCount,name+' visits');}" = some false := by kernel_rfl
example : inspect "assert(typeof TypedArray==='function');\nassert.sameValue(TypedArray,Object.getPrototypeOf(Uint8Array));\nvar hasFloat16Array=typeof Float16Array!=='undefined';\nvar expectCtors=[Float64Array,Float32Array,hasFloat16Array?Float32Array:undefined,Int32Array,Int16Array,Int8Array,Uint32Array,Uint16Array,Uint8Array,Uint8ClampedArray];\nif(!hasFloat16Array)expectCtors.splice(2,1);\nassert.compareArray(typedArrayConstructors,expectCtors,'types');\nvar callCounts={};var totalCallCount=0;\ntestWithTypedArrayConstructors(function(TA,makeCtorArg){var name=TA.name;callCounts[name]=(callCounts[name]||0)+1;totalCallCount++;});\nassert(totalCallCount>typedArrayConstructors.length,'more');\nvar expectEachCallCount=totalCallCount / /*number of types*/ typedArrayConstructors.length;\nfor(var i=0;i<typedArrayConstructors.length;i++){var name=typedArrayConstructors[i].name;assert.sameValue(callCounts[name],expectEachCallCount,name+' visits');}" = none := by kernel_rfl
example : inspect "assert(typeof TypedArray==='function');\nassert.sameValue(TypedArray,Object.getPrototypeOf(Uint8Array));\nvar hasFloat16Array=typeof Float16Array!=='undefined';\nvar expectCtors=[Float64Array,Float32Array,hasFloat16Array?Float16Array:undefined,Int32Array,Int16Array,Int8Array,Uint32Array,Uint16Array,Uint8Array,Uint8ClampedArray];\nif(!hasFloat16Array)expectCtors.splice(2,1);\nassert.compareArray(typedArrayConstructors,expectCtors,'types');\nvar callCounts={};var totalCallCount=0;\ntestWithTypedArrayConstructors(function(TA,makeCtorArg){var name=TA.name;callCounts[name]=(callCounts[name]||0)+1;totalCallCount\n++;});\nassert(totalCallCount>typedArrayConstructors.length,'more');\nvar expectEachCallCount=totalCallCount / /*number of types*/ typedArrayConstructors.length;\nfor(var i=0;i<typedArrayConstructors.length;i++){var name=typedArrayConstructors[i].name;assert.sameValue(callCounts[name],expectEachCallCount,name+' visits');}" = none := by kernel_rfl
example : inspect "assert(typeof TypedArray==='function');\nassert.sameValue(TypedArray,Object.getPrototypeOf(Uint8Array));\nvar hasFloat16Array=typeof Float16Array!=='undefined';\nvar expectCtors=[Float64Array,Float32Array,hasFloat16Array?Float16Array:undefined,Int32Array,Int16Array,Int8Array,Uint32Array,Uint16Array,Uint8Array,Uint8ClampedArray];\nif(!hasFloat16Array)expectCtors.splice(2,1);\nassert.compareArray(typedArrayConstructors,expectCtors,'types');\nvar callCounts={};var totalCallCount=0;\ntestWithTypedArrayConstructors(function(TA,makeCtorArg){var name=TA.name;callCounts[name]=(callCounts[name]||0)+1;totalCallCount++;});\nassert(totalCallCount>typedArrayConstructors.length,'more');\nvar expectEachCallCount=totalCallCount / /*number of types*/ typedArrayConstructors.length;\nfor(var i=0;i<typedArrayConstructors.length;i\n++){var name=typedArrayConstructors[i].name;assert.sameValue(callCounts[name],expectEachCallCount,name+' visits');}" = none := by kernel_rfl
example : inspect "assert(typeof TypedArray==='function');\nassert.sameValue(TypedArray,Object.getPrototypeOf(Uint8Array));\nvar hasFloat16Array=typeof Float16Array!=='undefined';\nvar expectCtors=[Float64Array,Float32Array,hasFloat16Array?Float16Array:undefined,Int32Array,Int16Array,Int8Array,Uint32Array,Uint16Array,Uint8Array,Uint8ClampedArray];\nif(!hasFloat16Array)expectCtors.splice(2,1);\nassert.compareArray(typedArrayConstructors,expectCtors,'types');\nvar callCounts={};var totalCallCount=0;\ntestWithTypedArrayConstructors(function(TA,makeCtorArg){var name=TA.name;callCounts[name]=(callCounts[name]||1)+1;totalCallCount++;});\nassert(totalCallCount>typedArrayConstructors.length,'more');\nvar expectEachCallCount=totalCallCount / /*number of types*/ typedArrayConstructors.length;\nfor(var i=0;i<typedArrayConstructors.length;i++){var name=typedArrayConstructors[i].name;assert.sameValue(callCounts[name],expectEachCallCount,name+' visits');}" = none := by kernel_rfl
example : inspect "assert(typeof TypedArray==='function');\nassert.sameValue(TypedArray,Object.getPrototypeOf(Uint8Array));\nvar hasFloat16Array=typeof Float16Array!=='undefined';\nvar expectCtors=[Float64Array,Float32Array,hasFloat16Array?Float16Array:undefined,Int32Array,Int16Array,Int8Array,Uint32Array,Uint16Array,Uint8Array,Uint8ClampedArray];\nif(!hasFloat16Array)expectCtors.splice(2,1);\nassert.compareArray(typedArrayConstructors,expectCtors,'types');\nvar callCounts={};var totalCallCount=0;\ntestWithTypedArrayConstructors(function(TA,makeCtorArg){var name=TA.name;callCounts[name]=(callCounts[name]||0)+1;totalCallCount++;});\nassert(totalCallCount>typedArrayConstructors.length,'more');\nvar expectEachCallCount=totalCallCount * /*number of types*/ typedArrayConstructors.length;\nfor(var i=0;i<typedArrayConstructors.length;i++){var name=typedArrayConstructors[i].name;assert.sameValue(callCounts[name],expectEachCallCount,name+' visits');}" = none := by kernel_rfl
example : inspect "assert(typeof TypedArray==='function');\nassert.sameValue(TypedArray,Object.getPrototypeOf(Uint8Array));\nvar hasFloat16Array=typeof Float16Array!=='undefined';\nvar expectCtors=[Float64Array,Float32Array,hasFloat16Array?Float16Array:undefined,Int32Array,Int16Array,Int8Array,Uint32Array,Uint16Array,Uint8Array,Uint8ClampedArray];\nif(!hasFloat16Array)expectCtors.splice(2,1);\nassert.compareArray(typedArrayConstructors,expectCtors,'types');\nvar callCounts={};var totalCallCount=0;\ntestWithTypedArrayConstructors(function(TA,makeCtorArg){var name=TA.Length;callCounts[name]=(callCounts[name]||0)+1;totalCallCount++;});\nassert(totalCallCount>typedArrayConstructors.length,'more');\nvar expectEachCallCount=totalCallCount / /*number of types*/ typedArrayConstructors.length;\nfor(var i=0;i<typedArrayConstructors.length;i++){var name=typedArrayConstructors[i].name;assert.sameValue(callCounts[name],expectEachCallCount,name+' visits');}" = none := by kernel_rfl

end JsProof.Test262.HarnessRoster.Tests

#print axioms JsProof.Test262.HarnessRoster.numeric
#print axioms JsProof.Test262.HarnessRoster.Visit
#print axioms JsProof.Test262.HarnessRoster.order
#print axioms JsProof.Test262.HarnessRoster.count
#print axioms JsProof.Test262.HarnessRoster.byName
#print axioms JsProof.Test262.HarnessRoster.byReference
#print axioms JsProof.Test262.HarnessRoster.names
#print axioms JsProof.Test262.HarnessRoster.shared
#print axioms JsProof.Test262.HarnessRoster.counted
#print axioms JsProof.Test262.HarnessRoster.once
#print axioms JsProof.Test262.HarnessRoster.per_constructor
#print axioms JsProof.Test262.HarnessRoster.total
#print axioms JsProof.Test262.HarnessRoster.limits
#print axioms JsProof.Test262.HarnessRoster.Distribution
#print axioms JsProof.Test262.HarnessRoster.distribution
#print axioms JsProof.Test262.HarnessRoster.special
#print axioms JsProof.Test262.HarnessRoster.scan
#print axioms JsProof.Test262.HarnessRoster.lex
#print axioms JsProof.Test262.HarnessRoster.Program
#print axioms JsProof.Test262.HarnessRoster.choose
#print axioms JsProof.Test262.HarnessRoster.expected
#print axioms JsProof.Test262.HarnessRoster.compare
#print axioms JsProof.Test262.HarnessRoster.approved
#print axioms JsProof.Test262.HarnessRoster.Decode.constructorName
#print axioms JsProof.Test262.HarnessRoster.Decode.entry
#print axioms JsProof.Test262.HarnessRoster.Decode.entries
#print axioms JsProof.Test262.HarnessRoster.Decode.start
#print axioms JsProof.Test262.HarnessRoster.Decode.callback
#print axioms JsProof.Test262.HarnessRoster.Decode.loop
#print axioms JsProof.Test262.HarnessRoster.parse
#print axioms JsProof.Test262.HarnessRoster.Runs
#print axioms JsProof.Test262.HarnessRoster.approved_iff
#print axioms JsProof.Test262.HarnessRoster.Pass
#print axioms JsProof.Test262.HarnessRoster.verified
#print axioms JsProof.Test262.HarnessRoster.Pass.replay
