import Test262SmTypedPoison
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmTypedPoison.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example : inspect "let buffer=new ArrayBuffer(12); let array=new Int32Array(buffer); $DETACHBUFFER(buffer); var POISON=(function(){var internalTarget={};var throwForAllTraps=new Proxy(internalTarget,{get(target,prop,receiver){assert.sameValue(target,internalTarget); assert.sameValue(receiver,throwForAllTraps); throw \"trap \"+prop+\" entered\";}});return new Proxy(throwForAllTraps,throwForAllTraps);}); assert.throws(TypeError,()=>{ array.sort(POISON); });assert.throws(TypeError,()=>{ array.values(); });assert.throws(TypeError,()=>{ array.slice(POISON,POISON); });" = some true := by kernel_rfl
example : inspect "// Synthetic\nvar ta=new Int32Array(0); $DETACHBUFFER(ta.buffer); assert.throws(TypeError,()=>Int32Array.from(ta));" = some true := by kernel_rfl
example : inspect "// Synthetic\nvar ta=new Int32Array(4096); $DETACHBUFFER(ta.buffer); assert.throws(TypeError,()=>Int32Array.from(ta));" = some true := by kernel_rfl
example : inspect "// Synthetic\nvar ta=new Int32Array(4097); $DETACHBUFFER(ta.buffer); assert.throws(TypeError,()=>Int32Array.from(ta));" = some false := by kernel_rfl
example : inspect "let buffer=new ArrayBuffer(10); let array=new Int32Array(buffer); $DETACHBUFFER(buffer); var POISON=(function(){var internalTarget={};var throwForAllTraps=new Proxy(internalTarget,{get(target,prop,receiver){assert.sameValue(target,internalTarget); assert.sameValue(receiver,throwForAllTraps); throw \"trap \"+prop+\" entered\";}});return new Proxy(throwForAllTraps,throwForAllTraps);}); assert.throws(TypeError,()=>{ array.sort(POISON); });assert.throws(TypeError,()=>{ array.values(); });assert.throws(TypeError,()=>{ array.slice(POISON,POISON); });" = some false := by kernel_rfl
example : inspect "let buffer=new ArrayBuffer(0); let array=new Int32Array(buffer); $DETACHBUFFER(buffer); var POISON=(function(){var internalTarget={};var throwForAllTraps=new Proxy(internalTarget,{get(target,prop,receiver){assert.sameValue(target,internalTarget); assert.sameValue(receiver,throwForAllTraps); throw \"trap \"+prop+\" entered\";}});return new Proxy(throwForAllTraps,throwForAllTraps);}); assert.throws(TypeError,()=>{ array.sort(POISON); });assert.throws(TypeError,()=>{ array.values(); });assert.throws(TypeError,()=>{ array.slice(POISON,POISON); });" = some true := by kernel_rfl
example : inspect "let buffer=new ArrayBuffer(12); let array=new Int32Array(buffer); $DETACHBUFFER(buffer); var POISON=(function(){var internalTarget={};var throwForAllTraps=new Proxy(internalTarget,{get(target,prop,receiver){assert.sameValue(target,internalTarget); assert.sameValue(receiver,throwForAllTraps); throw \"trap \"+prop+\" entered\";}});return new Proxy(throwForAllTraps,throwForAllTraps);}); assert.throws(TypeError,()=>{ array.set(POISON); });assert.throws(TypeError,()=>{ array.values(); });assert.throws(TypeError,()=>{ array.slice(POISON,POISON); });" = some false := by kernel_rfl
example : inspect "let buffer=new ArrayBuffer(12); let array=new Int32Array(buffer); $DETACHBUFFER(buffer); var POISON=(function(){var internalTarget={};var throwForAllTraps=new Proxy(internalTarget,{get(target,prop,receiver){assert.sameValue(target,internalTarget); assert.sameValue(receiver,throwForAllTraps); throw \"trap \"+prop+\" entered\";}});return new Proxy(throwForAllTraps,throwForAllTraps);}); assert.throws(TypeError,()=>{ array.sort(POISON); });assert.throws(TypeError,()=>{ array.subarray(); });assert.throws(TypeError,()=>{ array.slice(POISON,POISON); });" = some false := by kernel_rfl
example : inspect "let buffer=new ArrayBuffer(12); let array=new Int32Array(buffer); $DETACHBUFFER(buffer); var POISON=(function(){var internalTarget={};var throwForAllTraps=new Proxy(internalTarget,{get(target,prop,receiver){assert.sameValue(target,internalTarget); assert.sameValue(receiver,throwForAllTraps); throw \"trap \"+prop+\" entered\";}});return new Proxy(throwForAllTraps,throwForAllTraps);}); assert.throws(TypeError,()=>{ array.sort(POISON); });assert.throws(TypeError,()=>{ array.toString(); });assert.throws(TypeError,()=>{ array.slice(POISON,POISON); });" = some false := by kernel_rfl
example : inspect "let buffer=new ArrayBuffer(12); let array=new Int32Array(buffer); $DETACHBUFFER(buffer); var POISON=(function(){var internalTarget={};var throwForAllTraps=new Proxy(internalTarget,{get(target,prop,receiver){assert.sameValue(target,internalTarget); assert.sameValue(receiver,throwForAllTraps); throw \"trap \"+prop+\" entered\";}});return new Proxy(throwForAllTraps,throwForAllTraps);}); " = none := by kernel_rfl
example : inspect "let buffer=new ArrayBuffer(12); let array=new Int32Array(buffer); $DETACHBUFFER(buffer); var POISON=(function(){var internalTarget={};var throwForAllTraps=new Proxy(internalTarget,{get(target,prop,receiver){assert.sameValue(target,internalTarget); assert.sameValue(receiver,throwForAllTraps); throw \"trap \"+prop+\" entered\";}});return new Proxy(throwForAllTraps,throwForAllTraps);})(); assert.throws(TypeError,()=>{ array.sort(POISON); });assert.throws(TypeError,()=>{ array.values(); });assert.throws(TypeError,()=>{ array.slice(POISON,POISON); });" = none := by kernel_rfl
example : inspect "let buffer=new ArrayBuffer(12); let array=new Int32Array(buffer); $DETACHBUFFER(buffer); var POISON=(function(){var internalTarget={};var throwForAllTraps=new Proxy(internalTarget,{get(target,prop,receiver){assert.sameValue(target,internalTarget); assert.sameValue(receiver,throwForAllTraps); throw\n\"trap \"+prop+\" entered\";}});return new Proxy(throwForAllTraps,throwForAllTraps);}); assert.throws(TypeError,()=>{ array.sort(POISON); });assert.throws(TypeError,()=>{ array.values(); });assert.throws(TypeError,()=>{ array.slice(POISON,POISON); });" = none := by kernel_rfl
example : inspect "let buffer=new ArrayBuffer(12); let array=new Int32Array(buffer); $DETACHBUFFER(buffer); var POISON=(function(){var internalTarget={};var throwForAllTraps=new Proxy(internalTarget,{get(target,prop,receiver){assert.sameValue(target,internalTarget); assert.sameValue(receiver,throwForAllTraps); throw \"trap \"+prop+\" entered\";}});return\nnew Proxy(throwForAllTraps,throwForAllTraps);}); assert.throws(TypeError,()=>{ array.sort(POISON); });assert.throws(TypeError,()=>{ array.values(); });assert.throws(TypeError,()=>{ array.slice(POISON,POISON); });" = none := by kernel_rfl
example : inspect "let buffer=new ArrayBuffer(12); let array=new Int32Array(buffer); $DETACHBUFFER(buffer); var POISON=(function(){var internalTarget={};var throwForAllTraps=new Proxy(internalTarget,{get(target,prop,receiver){assert.sameValue(target,internalTarget); assert.sameValue(receiver,throwForAllTraps); throw \"trap \"+prop+\" entered\";}});return new Proxy(throwForAllTraps,throwForAllTraps);}); assert.throws(TypeError,()=>{ array.sort(POISON); });assert.throws(TypeError,()=>{ array.values(); });assert.throws(TypeError,()=>{ array.slice(POISON,array); });" = none := by kernel_rfl
example : inspect "// Synthetic\nvar ta=new Int32Array(0); $DETACHBUFFER(ta); assert.throws(TypeError,()=>Int32Array.from(ta));" = none := by kernel_rfl
example : inspect "// Synthetic\nvar ta=new Int32Array(0); $DETACHBUFFER(ta.buffer); assert.throws(TypeError,()=>Int32Array.from(ta,POISON));" = none := by kernel_rfl

end JsProof.Test262.SmTypedPoison.Tests

#print axioms JsProof.Test262.SmTypedPoison.lex
#print axioms JsProof.Test262.SmTypedPoison.piece
#print axioms JsProof.Test262.SmTypedPoison.scheme
#print axioms JsProof.Test262.SmTypedPoison.Body
#print axioms JsProof.Test262.SmTypedPoison.Arguments
#print axioms JsProof.Test262.SmTypedPoison.Probe
#print axioms JsProof.Test262.SmTypedPoison.Program
#print axioms JsProof.Test262.SmTypedPoison.poison
#print axioms JsProof.Test262.SmTypedPoison.arguments
#print axioms JsProof.Test262.SmTypedPoison.checks
#print axioms JsProof.Test262.SmTypedPoison.parse
#print axioms JsProof.Test262.SmTypedPoison.backing
#print axioms JsProof.Test262.SmTypedPoison.checkLength
#print axioms JsProof.Test262.SmTypedPoison.layout
#print axioms JsProof.Test262.SmTypedPoison.expected
#print axioms JsProof.Test262.SmTypedPoison.actual
#print axioms JsProof.Test262.SmTypedPoison.complete
#print axioms JsProof.Test262.SmTypedPoison.Setup
#print axioms JsProof.Test262.SmTypedPoison.Setup.record
#print axioms JsProof.Test262.SmTypedPoison.setup_iff
#print axioms JsProof.Test262.SmTypedPoison.Setup.size
#print axioms JsProof.Test262.SmTypedPoison.methodFrom
#print axioms JsProof.Test262.SmTypedPoison.methodValues
#print axioms JsProof.Test262.SmTypedPoison.Factory
#print axioms JsProof.Test262.SmTypedPoison.Iterator
#print axioms JsProof.Test262.SmTypedPoison.factory
#print axioms JsProof.Test262.SmTypedPoison.iterator
#print axioms JsProof.Test262.SmTypedPoison.Stopped
#print axioms JsProof.Test262.SmTypedPoison.stopped
#print axioms JsProof.Test262.SmTypedPoison.From
#print axioms JsProof.Test262.SmTypedPoison.from_iff
#print axioms JsProof.Test262.SmTypedPoison.Arguments.values
#print axioms JsProof.Test262.SmTypedPoison.callable
#print axioms JsProof.Test262.SmTypedPoison.Event
#print axioms JsProof.Test262.SmTypedPoison.order
#print axioms JsProof.Test262.SmTypedPoison.allowed
#print axioms JsProof.Test262.SmTypedPoison.safe
#print axioms JsProof.Test262.SmTypedPoison.Early
#print axioms JsProof.Test262.SmTypedPoison.safe_iff
#print axioms JsProof.Test262.SmTypedPoison.Series
#print axioms JsProof.Test262.SmTypedPoison.series_iff
#print axioms JsProof.Test262.SmTypedPoison.Series.size
#print axioms JsProof.Test262.SmTypedPoison.Series.silent
#print axioms JsProof.Test262.SmTypedPoison.Closure
#print axioms JsProof.Test262.SmTypedPoison.Declared
#print axioms JsProof.Test262.SmTypedPoison.declared
#print axioms JsProof.Test262.SmTypedPoison.Done
#print axioms JsProof.Test262.SmTypedPoison.Done.summary
#print axioms JsProof.Test262.SmTypedPoison.approved
#print axioms JsProof.Test262.SmTypedPoison.Runs
#print axioms JsProof.Test262.SmTypedPoison.approved_iff
#print axioms JsProof.Test262.SmTypedPoison.Pass
#print axioms JsProof.Test262.SmTypedPoison.verified
#print axioms JsProof.Test262.SmTypedPoison.Pass.replay
