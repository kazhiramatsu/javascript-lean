import Test262SmTypedReplace
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmTypedReplace.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example : (Operand.mk true .half).read.finiteUnits = some (true,2^1073) := by kernel_rfl
example : (Operand.mk true .infinity).read = Number.negInfinity := by kernel_rfl
example : (Operand.mk false .nan).read = Number.nan := by kernel_rfl
example : Objects.ArraySearch.truncate (Operand.mk true .half).read = Objects.ArraySearch.truncate (.ofNat 0) := by kernel_rfl

example : inspect "class Err{} const indices=[-Infinity,-11,-0.5,-0,0,0.5,13,Infinity,NaN];let value={valueOf(){throw new Err;}};let ta=new Int32Array(6);for(let index of indices){assert.throws(Err,()=>ta.with(index,value),Err);}for(let index of indices){let ta=new Int32Array(2);let value={valueOf(){$DETACHBUFFER(ta.buffer);return 77;}};assert.throws(RangeError,()=>ta.with(index,value));}" = some true := by kernel_rfl
example : inspect "class Err{} const indices=[-0];let value={valueOf(){throw new Err;}};let ta=new Int32Array(0);for(let index of indices){assert.throws(Err,()=>ta.with(index,value),Err);}for(let index of indices){let ta=new Int32Array(0);let value={valueOf(){$DETACHBUFFER(ta.buffer);return 77;}};assert.throws(RangeError,()=>ta.with(index,value));}" = some true := by kernel_rfl
example : inspect "class Err{} const indices=[-Infinity,-11,-0.5,-0,0,0.5,13,Infinity,NaN];let value={valueOf(){throw new Err;}};let ta=new Int32Array(4097);for(let index of indices){assert.throws(Err,()=>ta.with(index,value),Err);}for(let index of indices){let ta=new Int32Array(2);let value={valueOf(){$DETACHBUFFER(ta.buffer);return 77;}};assert.throws(RangeError,()=>ta.with(index,value));}" = some false := by kernel_rfl
example : inspect "class Err{} const indices=[-Infinity,-11,-0.5,-0,0,0.5,13,Infinity,NaN];let value={valueOf(){throw\nnew Err;}};let ta=new Int32Array(6);for(let index of indices){assert.throws(Err,()=>ta.with(index,value),Err);}for(let index of indices){let ta=new Int32Array(2);let value={valueOf(){$DETACHBUFFER(ta.buffer);return 77;}};assert.throws(RangeError,()=>ta.with(index,value));}" = none := by kernel_rfl
example : inspect "class Err{} const indices=[-Infinity,-11,-0.5,-0,0,0.5,13,Infinity,NaN];let value={valueOf(){throw new Err;}};let ta=new Int32Array(6);for(let index of indices){assert.throws(Err,()=>ta.with(index,value),Err, true);}for(let index of indices){let ta=new Int32Array(2);let value={valueOf(){$DETACHBUFFER(ta.buffer);return 77;}};assert.throws(RangeError,()=>ta.with(index,value));}" = none := by kernel_rfl
example : inspect "class Err{} const indices=[-Infinity,-11,-0.5,-0,0,0.5,13,Infinity,NaN];let value={valueOf(){throw new Err;}};let ta=new Int32Array(6);for(let index of other){assert.throws(Err,()=>ta.with(index,value),Err);}for(let index of indices){let ta=new Int32Array(2);let value={valueOf(){$DETACHBUFFER(ta.buffer);return 77;}};assert.throws(RangeError,()=>ta.with(index,value));}" = none := by kernel_rfl
example : inspect "class Err{} const indices=[-Infinity,-11,-0.5,-0,0,0.5,13,Infinity,NaN];let value={valueOf(){throw new Err;}};let ta=new Int32Array(6);for(let index of indices){assert.throws(Err,()=>ta.with(value,index),Err);}for(let index of indices){let ta=new Int32Array(2);let value={valueOf(){$DETACHBUFFER(ta.buffer);return 77;}};assert.throws(RangeError,()=>ta.with(index,value));}" = none := by kernel_rfl
example : inspect "class Err{} const indices=[-Infinity,-11,-0.5,-0,0,0.5,13,Infinity,NaN];let value={valueOf(){throw new Err;}};let ta=new Int32Array(6);for(let index of indices){assert.throws(Err,()=>ta.with(index,value),Err);}for(let index of indices){let ta=new Int32Array(2);let value={valueOf(){$DETACHBUFFER(value.buffer);return 77;}};assert.throws(RangeError,()=>ta.with(index,value));}" = none := by kernel_rfl
example : inspect "class Err{} const indices=[-Infinity,-11,-0.5,-0,0,0.5,13,Infinity,NaN];let value={valueOf(){throw new Err;}};let ta=new Int32Array(6);for(let index of indices){assert.throws(Err,()=>ta.with(index,value),Err);}for(let index of indices){let ta=new Int32Array(2);let value={valueOf(){$DETACHBUFFER(ta.buffer);return 77;}};assert.throws(TypeError,()=>ta.with(index,value));}" = none := by kernel_rfl
example : inspect "class Err{} const indices=[-Infinity,-11,-0.5,-0,0,0.5,13,Infinity,NaN];let value={valueOf(){throw new Err;}};let ta=new Int32Array(6);for(let index of indices){assert.throws(Err,()=>ta.with(index,value),Err);}for(let index of indices){let ta=new Int32Array(2);let value={valueOf(){$DETACHBUFFER(ta.buffer);return\n77;}};assert.throws(RangeError,()=>ta.with(index,value));}" = none := by kernel_rfl
example : inspect "class Err{} const indices=[-Infinity,-11,-0.4,-0,0,0.5,13,Infinity,NaN];let value={valueOf(){throw new Err;}};let ta=new Int32Array(6);for(let index of indices){assert.throws(Err,()=>ta.with(index,value),Err);}for(let index of indices){let ta=new Int32Array(2);let value={valueOf(){$DETACHBUFFER(ta.buffer);return 77;}};assert.throws(RangeError,()=>ta.with(index,value));}" = none := by kernel_rfl
example : inspect "class Err{} const indices=[-Infinity,-11,-0.5,-0,0,0.5,13,Infinity,NaN];let value={valueOf(){throw new TypeError;}};let ta=new Int32Array(6);for(let index of indices){assert.throws(Err,()=>ta.with(index,value),Err);}for(let index of indices){let ta=new Int32Array(2);let value={valueOf(){$DETACHBUFFER(ta.buffer);return 77;}};assert.throws(RangeError,()=>ta.with(index,value));}" = none := by kernel_rfl

end JsProof.Test262.SmTypedReplace.Tests

#print axioms JsProof.Test262.SmTypedReplace.ctor
#print axioms JsProof.Test262.SmTypedReplace.proto
#print axioms JsProof.Test262.SmTypedReplace.box
#print axioms JsProof.Test262.SmTypedReplace.argument
#print axioms JsProof.Test262.SmTypedReplace.cell
#print axioms JsProof.Test262.SmTypedReplace.seed
#print axioms JsProof.Test262.SmTypedReplace.extended
#print axioms JsProof.Test262.SmTypedReplace.Stable
#print axioms JsProof.Test262.SmTypedReplace.added
#print axioms JsProof.Test262.SmTypedReplace.seeded
#print axioms JsProof.Test262.SmTypedReplace.Stable.after
#print axioms JsProof.Test262.SmTypedReplace.entry
#print axioms JsProof.Test262.SmTypedReplace.raised
#print axioms JsProof.Test262.SmTypedReplace.dispatch
#print axioms JsProof.Test262.SmTypedReplace.methods
#print axioms JsProof.Test262.SmTypedReplace.fallible
#print axioms JsProof.Test262.SmTypedReplace.failure
#print axioms JsProof.Test262.SmTypedReplace.Thrown
#print axioms JsProof.Test262.SmTypedReplace.thrown
#print axioms JsProof.Test262.SmTypedReplace.arrive
#print axioms JsProof.Test262.SmTypedReplace.Caught
#print axioms JsProof.Test262.SmTypedReplace.caught
#print axioms JsProof.Test262.SmTypedReplace.messageBase
#print axioms JsProof.Test262.SmTypedReplace.messageOps
#print axioms JsProof.Test262.SmTypedReplace.message
#print axioms JsProof.Test262.SmTypedReplace.Padded
#print axioms JsProof.Test262.SmTypedReplace.padded
#print axioms JsProof.Test262.SmTypedReplace.class_message
#print axioms JsProof.Test262.SmTypedReplace.lex
#print axioms JsProof.Test262.SmTypedReplace.piece
#print axioms JsProof.Test262.SmTypedReplace.scheme
#print axioms JsProof.Test262.SmTypedReplace.Index
#print axioms JsProof.Test262.SmTypedReplace.Index.read
#print axioms JsProof.Test262.SmTypedReplace.half_exact
#print axioms JsProof.Test262.SmTypedReplace.Operand
#print axioms JsProof.Test262.SmTypedReplace.Operand.read
#print axioms JsProof.Test262.SmTypedReplace.negative_zero
#print axioms JsProof.Test262.SmTypedReplace.Program
#print axioms JsProof.Test262.SmTypedReplace.unsigned
#print axioms JsProof.Test262.SmTypedReplace.arguments
#print axioms JsProof.Test262.SmTypedReplace.decl
#print axioms JsProof.Test262.SmTypedReplace.loop
#print axioms JsProof.Test262.SmTypedReplace.boxHead
#print axioms JsProof.Test262.SmTypedReplace.close
#print axioms JsProof.Test262.SmTypedReplace.invoke
#print axioms JsProof.Test262.SmTypedReplace.parse
#print axioms JsProof.Test262.SmTypedReplace.entrypoint
#print axioms JsProof.Test262.SmTypedReplace.emit
#print axioms JsProof.Test262.SmTypedReplace.Interrupted
#print axioms JsProof.Test262.SmTypedReplace.interrupted
#print axioms JsProof.Test262.SmTypedReplace.interrupted_all
#print axioms JsProof.Test262.SmTypedReplace.count_early
#print axioms JsProof.Test262.SmTypedReplace.lost
#print axioms JsProof.Test262.SmTypedReplace.Rejected
#print axioms JsProof.Test262.SmTypedReplace.rejected
#print axioms JsProof.Test262.SmTypedReplace.rejected_all
#print axioms JsProof.Test262.SmTypedReplace.count_late
#print axioms JsProof.Test262.SmTypedReplace.approved
#print axioms JsProof.Test262.SmTypedReplace.Traversed
#print axioms JsProof.Test262.SmTypedReplace.Runs
#print axioms JsProof.Test262.SmTypedReplace.approved_iff
#print axioms JsProof.Test262.SmTypedReplace.Traversed.exact_count
#print axioms JsProof.Test262.SmTypedReplace.Pass
#print axioms JsProof.Test262.SmTypedReplace.verified
#print axioms JsProof.Test262.SmTypedReplace.Pass.replay
