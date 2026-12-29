import Test262TypedOtherSet
import Test262Reflexivity

/-!
Short independent sources change observations, coercion and syntax one at a time.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedOtherSet
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.TypedOtherSet.bracket
#print axioms JsProof.Test262.TypedOtherSet.Place.origin
#print axioms JsProof.Test262.TypedOtherSet.forwarded
#print axioms JsProof.Test262.TypedOtherSet.silent
#print axioms JsProof.Test262.TypedOtherSet.TypedEffect.unchanged
#print axioms JsProof.Test262.TypedOtherSet.no_setter
#print axioms JsProof.Test262.TypedOtherSet.available
#print axioms JsProof.Test262.TypedOtherSet.verified
#print axioms JsProof.Test262.TypedOtherSet.passBoth

def probe (s : String) := match fragment s with
  | some ts => (parse ts).any verify
  | _ => false

def scans (s : String) := (fragment s).isSome

theorem helper_boundary : scans "testWithTypedArrayConstructors(function(TA,makeCtorArg){function coerceValue(value){return new TA(makeCtorArg([value]))[0];}" = true := by kernel_rfl
theorem other_callback_head : scans "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){function coerceValue(value){return new TA(makeCtorArg([value]))[0];}" = false := by kernel_rfl
theorem wrong_helper_element : scans "testWithTypedArrayConstructors(function(TA,makeCtorArg){function coerceValue(value){return new TA(makeCtorArg([value]))[2];}" = false := by kernel_rfl
theorem helper_line_terminator : scans "testWithTypedArrayConstructors(function(TA,makeCtorArg){function coerceValue(value){return\nnew TA(makeCtorArg([value]))[0];}" = false := by kernel_rfl
theorem other_brace : scans "function f(){}" = false := by kernel_rfl

#print axioms JsProof.Test262.TypedOtherSet.helper_boundary
#print axioms JsProof.Test262.TypedOtherSet.helper_line_terminator

theorem chain : probe "var valueOfCalls=0;var value={valueOf:function(){++valueOfCalls;return 2.3;},};\n\ntestWithTypedArrayConstructors(function(TA,makeCtorArg){var target,receiver;\n\nObject.defineProperty(TA.prototype,0,{get:function(){throw new Test262Error(\"read\");},set:function(_v){throw new Test262Error(\"write\");},configurable:true,});\n\ntarget=new TA(makeCtorArg([0]));receiver=Object.preventExtensions(Object.create(target));assert.throws(TypeError,function(){\"use strict\";receiver[0]=value;});assert.sameValue(target[0],0);assert(!receiver.hasOwnProperty(0));\n\nassert(delete TA.prototype[0]);\n\n},null,[\"passthrough\"]);assert.sameValue(valueOfCalls,0);" = true := by kernel_rfl
theorem converted_same : probe "var valueOfCalls=0;var value={valueOf:function(){++valueOfCalls;return 2.3;},};\n\ntestWithTypedArrayConstructors(function(TA,makeCtorArg){function coerceValue(value){return new TA(makeCtorArg([value]))[0];}var target,receiver;\n\nObject.defineProperty(TA.prototype,0,{get:function(){throw new Test262Error(\"read\");},set:function(_v){throw new Test262Error(\"write\");},configurable:true,});\n\ntarget=new TA(makeCtorArg([0]));receiver=new TA(makeCtorArg([1]));assert(Reflect.set(target,0,new Number(2.3),receiver));assert.sameValue(target[0],0);assert.sameValue(receiver[0],coerceValue(new Number(2.3)));\n\nassert(delete TA.prototype[0]);\n\n},null,[\"passthrough\"]);assert.sameValue(valueOfCalls,0);" = true := by kernel_rfl
theorem proxy_count : probe "var valueOfCalls=0;var value={valueOf:function(){++valueOfCalls;return 2n;},};\n\ntestWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var target,receiver;\n\nObject.defineProperty(TA.prototype,0,{get:function(){throw new Test262Error(\"read\");},set:function(_v){throw new Test262Error(\"write\");},configurable:true,});\n\nvar proxyTrapCalls=0;target=new TA(makeCtorArg([0n]));receiver=new Proxy(Object.create(target),{defineProperty(_target,key,desc){++proxyTrapCalls;Object.defineProperty(_target,key,desc);return true;},});receiver[0]=value;assert.sameValue(target[0],0n);assert.sameValue(receiver[0],value);assert.sameValue(proxyTrapCalls,1);\n\nassert(delete TA.prototype[0]);\n\n},null,[\"passthrough\"]);assert.sameValue(valueOfCalls,0);" = true := by kernel_rfl
theorem array_length : probe "var valueOfCalls=0;var value={valueOf:function(){++valueOfCalls;return 2.3;},};\n\ntestWithTypedArrayConstructors(function(TA,makeCtorArg){var target,receiver;\n\nObject.defineProperty(TA.prototype,0,{get:function(){throw new Test262Error(\"read\");},set:function(_v){throw new Test262Error(\"write\");},configurable:true,});\n\ntarget=new TA(makeCtorArg([0]));receiver=Object.setPrototypeOf([],target);receiver[0]=value;assert.sameValue(target[0],0);assert.sameValue(receiver[0],value);assert.sameValue(receiver.length,1);\n\nassert(delete TA.prototype[0]);\n\n},null,[\"passthrough\"]);assert.sameValue(valueOfCalls,0);" = true := by kernel_rfl
theorem bad_index : probe "var valueOfCalls=0;var value={valueOf:function(){++valueOfCalls;return 2n;},};\n\ntestWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var target,receiver;\n\n[1,1.5,-1].forEach(function(key){Object.defineProperty(TA.prototype,key,{get:function(){throw new Test262Error(key+\"read\");},set:function(_v){throw new Test262Error(key+\"write\");},configurable:true,});\n\ntarget=new TA(makeCtorArg([0n]));receiver={};assert(Reflect.set(target,key,value,receiver),\"index \"+key+\" unused\");assert(!target.hasOwnProperty(key));assert(!receiver.hasOwnProperty(key));\n\nassert(delete TA.prototype[key]);});\n\ntarget=new TA(makeCtorArg([0n]));receiver=new TA(makeCtorArg([1n,1n]));assert(Reflect.set(target,1,value,receiver));assert(!target.hasOwnProperty(1));assert.sameValue(receiver[0],1n);\n\n},null,[\"passthrough\"]);assert.sameValue(valueOfCalls,0);" = false := by kernel_rfl
theorem bad_count : probe "var valueOfCalls=0;var value={valueOf:function(){++valueOfCalls;return 2n;},};\n\ntestWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var target,receiver;\n\nObject.defineProperty(TA.prototype,0,{get:function(){throw new Test262Error(\"read\");},set:function(_v){throw new Test262Error(\"write\");},configurable:true,});\n\nvar proxyTrapCalls=0;target=new TA(makeCtorArg([0n]));receiver=new Proxy(Object.create(target),{defineProperty(_target,key,desc){++proxyTrapCalls;Object.defineProperty(_target,key,desc);return true;},});receiver[0]=value;assert.sameValue(target[0],0n);assert.sameValue(receiver[0],value);assert.sameValue(proxyTrapCalls,0);\n\nassert(delete TA.prototype[0]);\n\n},null,[\"passthrough\"]);assert.sameValue(valueOfCalls,0);" = false := by kernel_rfl
theorem bad_wrapper : probe "var valueOfCalls=0;var value={valueOf:function(){++valueOfCalls;return 2.3;},};\n\ntestWithTypedArrayConstructors(function(TA,makeCtorArg){function coerceValue(value){return new TA(makeCtorArg([value]))[0];}var target,receiver;\n\nObject.defineProperty(TA.prototype,0,{get:function(){throw new Test262Error(\"read\");},set:function(_v){throw new Test262Error(\"write\");},configurable:true,});\n\ntarget=new TA(makeCtorArg([0]));receiver=new TA(makeCtorArg([1]));assert(Reflect.set(target,0,value,receiver));assert.sameValue(target[0],0);assert.sameValue(receiver[0],coerceValue(new Number(2.3)));\n\nassert(delete TA.prototype[0]);\n\n},null,[\"passthrough\"]);assert.sameValue(valueOfCalls,0);" = false := by kernel_rfl
theorem wrong_status : probe "var valueOfCalls=0;var value={valueOf:function(){++valueOfCalls;return 2n;},};\n\ntestWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var target,receiver;\n\n[1,1.5,-1].forEach(function(key){Object.defineProperty(TA.prototype,key,{get:function(){throw new Test262Error(key+\"read\");},set:function(_v){throw new Test262Error(key+\"write\");},configurable:true,});\n\ntarget=new TA(makeCtorArg([0n]));receiver={};assert(Reflect.set(target,key,value,receiver),\"index \"+key+\" unused\");assert(!target.hasOwnProperty(key));assert(!receiver.hasOwnProperty(key));\n\nassert(delete TA.prototype[key]);});\n\ntarget=new TA(makeCtorArg([0n]));receiver=new TA(makeCtorArg([1n,1n]));assert(!Reflect.set(target,1,value,receiver));assert(!target.hasOwnProperty(1));assert.sameValue(receiver[1],1n);\n\n},null,[\"passthrough\"]);assert.sameValue(valueOfCalls,0);" = false := by kernel_rfl
theorem missing_strict : probe "var valueOfCalls=0;var value={valueOf:function(){++valueOfCalls;return 2.3;},};\n\ntestWithTypedArrayConstructors(function(TA,makeCtorArg){var target,receiver;\n\nObject.defineProperty(TA.prototype,0,{get:function(){throw new Test262Error(\"read\");},set:function(_v){throw new Test262Error(\"write\");},configurable:true,});\n\ntarget=new TA(makeCtorArg([0]));receiver=Object.preventExtensions(Object.create(target));assert.throws(TypeError,function(){receiver[0]=value;});assert.sameValue(target[0],0);assert(!receiver.hasOwnProperty(0));\n\nassert(delete TA.prototype[0]);\n\n},null,[\"passthrough\"]);assert.sameValue(valueOfCalls,0);" = false := by kernel_rfl
theorem newline : probe "var valueOfCalls=0;var value={valueOf:function(){++valueOfCalls;return\n2.3;},};\n\ntestWithTypedArrayConstructors(function(TA,makeCtorArg){var target,receiver;\n\nObject.defineProperty(TA.prototype,0,{get:function(){throw new Test262Error(\"read\");},set:function(_v){throw new Test262Error(\"write\");},configurable:true,});\n\ntarget=new TA(makeCtorArg([0]));receiver=Object.preventExtensions(Object.create(target));assert.throws(TypeError,function(){\"use strict\";receiver[0]=value;});assert.sameValue(target[0],0);assert(!receiver.hasOwnProperty(0));\n\nassert(delete TA.prototype[0]);\n\n},null,[\"passthrough\"]);assert.sameValue(valueOfCalls,0);" = false := by kernel_rfl
theorem missed_route : probe "var valueOfCalls=0;var value={valueOf:function(){++valueOfCalls;return 2n;},};\n\ntestWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var target,receiver;\n\n[1,1.5,-1].forEach(function(key){Object.defineProperty(TA.prototype,key,{get:function(){throw new Test262Error(key+\"read\");},set:function(_v){throw new Test262Error(key+\"write\");},configurable:true,});\n\ntarget=new TA(makeCtorArg([0n]));receiver={};assert(Reflect.set(target,key,value,receiver),\"index \"+key+\" unused\");assert(!target.hasOwnProperty(key));assert(!receiver.hasOwnProperty(key));\n\nassert(delete TA.prototype[key]);});\n\ntarget=new TA(makeCtorArg([0n]));receiver=new TA(makeCtorArg([1n,1n]));assert(Reflect.set(target,1,value,receiver));assert(!target.hasOwnProperty(1));assert.sameValue(receiver[1],1n);\n\n},null,[\"passthrough\"]);assert.sameValue(valueOfCalls,0);" = true := by kernel_rfl



#print axioms JsProof.Test262.TypedOtherSet.chain
#print axioms JsProof.Test262.TypedOtherSet.converted_same
#print axioms JsProof.Test262.TypedOtherSet.proxy_count
#print axioms JsProof.Test262.TypedOtherSet.array_length
#print axioms JsProof.Test262.TypedOtherSet.bad_index
#print axioms JsProof.Test262.TypedOtherSet.bad_count
#print axioms JsProof.Test262.TypedOtherSet.bad_wrapper
#print axioms JsProof.Test262.TypedOtherSet.wrong_status
#print axioms JsProof.Test262.TypedOtherSet.missing_strict
#print axioms JsProof.Test262.TypedOtherSet.newline
#print axioms JsProof.Test262.TypedOtherSet.missed_route
end JsProof.Test262.TypedOtherSet
