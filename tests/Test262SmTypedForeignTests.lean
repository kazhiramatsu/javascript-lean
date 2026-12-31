import Test262SmTypedForeign
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmTypedForeign.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example : inspect "const thisGlobal=this;const otherGlobal=$262.createRealm().global;\nconst typedArrays=[otherGlobal.eval('new Int32Array(0)')];\nif(this.SharedArrayBuffer){typedArrays.push(otherGlobal.eval('new Int32Array(new SharedArrayBuffer(0))'));}\nfor(let typedArray of typedArrays){Object.defineProperty(typedArray.buffer,'constructor',{get(){throw new Error('blocked');}});\nfor(let ctor of typedArrayConstructors){let newTypedArray=new ctor(typedArray);assert.sameValue(Object.getPrototypeOf(newTypedArray),ctor.prototype);assert.sameValue(Object.getPrototypeOf(newTypedArray.buffer),ArrayBuffer.prototype);assert.sameValue(newTypedArray.buffer.constructor,ArrayBuffer);}}" = some true := by kernel_rfl
example : inspect "const thisGlobal=this;const otherGlobal=$262.createRealm().global;\nconst typedArrays=[otherGlobal.eval('new Int32Array(1)')];\nif(this.SharedArrayBuffer){typedArrays.push(otherGlobal.eval('new Int32Array(new SharedArrayBuffer(0))'));}\nfor(let typedArray of typedArrays){Object.defineProperty(typedArray.buffer,'constructor',{get(){throw new Error('blocked');}});\nfor(let ctor of typedArrayConstructors){let newTypedArray=new ctor(typedArray);assert.sameValue(Object.getPrototypeOf(newTypedArray),ctor.prototype);assert.sameValue(Object.getPrototypeOf(newTypedArray.buffer),ArrayBuffer.prototype);assert.sameValue(newTypedArray.buffer.constructor,ArrayBuffer);}}" = some false := by kernel_rfl
example : inspect "const thisGlobal=this;const otherGlobal=$262.createRealm().global;\nconst typedArrays=[otherGlobal.eval('new Int32Array(0);malicious()')];\nif(this.SharedArrayBuffer){typedArrays.push(otherGlobal.eval('new Int32Array(new SharedArrayBuffer(0))'));}\nfor(let typedArray of typedArrays){Object.defineProperty(typedArray.buffer,'constructor',{get(){throw new Error('blocked');}});\nfor(let ctor of typedArrayConstructors){let newTypedArray=new ctor(typedArray);assert.sameValue(Object.getPrototypeOf(newTypedArray),ctor.prototype);assert.sameValue(Object.getPrototypeOf(newTypedArray.buffer),ArrayBuffer.prototype);assert.sameValue(newTypedArray.buffer.constructor,ArrayBuffer);}}" = some false := by kernel_rfl
example : inspect "const thisGlobal=this;const otherGlobal=$262.createRealm().global;\nconst typedArrays=[otherGlobal.eval('new Int32Array(0)')];\nif(this.SharedArrayBuffer){typedArrays.push(otherGlobal.eval('new Int32Array(new ArrayBuffer(0))'));}\nfor(let typedArray of typedArrays){Object.defineProperty(typedArray.buffer,'constructor',{get(){throw new Error('blocked');}});\nfor(let ctor of typedArrayConstructors){let newTypedArray=new ctor(typedArray);assert.sameValue(Object.getPrototypeOf(newTypedArray),ctor.prototype);assert.sameValue(Object.getPrototypeOf(newTypedArray.buffer),ArrayBuffer.prototype);assert.sameValue(newTypedArray.buffer.constructor,ArrayBuffer);}}" = some false := by kernel_rfl
example : inspect "const thisGlobal=this;const otherGlobal=$262.createRealm().global;\nconst typedArrays=[eval('new Int32Array(0)')];\nif(this.SharedArrayBuffer){typedArrays.push(otherGlobal.eval('new Int32Array(new SharedArrayBuffer(0))'));}\nfor(let typedArray of typedArrays){Object.defineProperty(typedArray.buffer,'constructor',{get(){throw new Error('blocked');}});\nfor(let ctor of typedArrayConstructors){let newTypedArray=new ctor(typedArray);assert.sameValue(Object.getPrototypeOf(newTypedArray),ctor.prototype);assert.sameValue(Object.getPrototypeOf(newTypedArray.buffer),ArrayBuffer.prototype);assert.sameValue(newTypedArray.buffer.constructor,ArrayBuffer);}}" = none := by kernel_rfl
example : inspect "const thisGlobal=this;const otherGlobal=$262.createRealm().global;\nconst typedArrays=[otherGlobal.eval('new Int32Array(0)')];\nif(this.SharedArrayBuffer){typedArrays.push(otherGlobal.eval('new Int32Array(new SharedArrayBuffer(0))'));}\nfor(let typedArray of typedArrays){Object.defineProperty(typedArray.buffer,'constructor',{get(){throw new Error('blocked');}});\nfor(let ctor of typedArrayConstructors){let newTypedArray=new ctor(typedArray);assert.sameValue(Object.getPrototypeOf(newTypedArray),otherGlobal.ctor.prototype);assert.sameValue(Object.getPrototypeOf(newTypedArray.buffer),ArrayBuffer.prototype);assert.sameValue(newTypedArray.buffer.constructor,ArrayBuffer);}}" = none := by kernel_rfl
example : inspect "const thisGlobal=this;const otherGlobal=$262.createRealm().global;\nconst typedArrays=[otherGlobal.eval('new Int32Array(0)')];\nif(this.SharedArrayBuffer){typedArrays.push(otherGlobal.eval('new Int32Array(new SharedArrayBuffer(0))'));}\nfor(let typedArray of typedArrays){Object.defineProperty(typedArray.buffer,'constructor',{get(){throw\nnew Error('blocked');}});\nfor(let ctor of typedArrayConstructors){let newTypedArray=new ctor(typedArray);assert.sameValue(Object.getPrototypeOf(newTypedArray),ctor.prototype);assert.sameValue(Object.getPrototypeOf(newTypedArray.buffer),ArrayBuffer.prototype);assert.sameValue(newTypedArray.buffer.constructor,ArrayBuffer);}}" = none := by kernel_rfl

end JsProof.Test262.SmTypedForeign.Tests

#print axioms JsProof.Test262.SmTypedForeign.Kind
#print axioms JsProof.Test262.SmTypedForeign.lex
#print axioms JsProof.Test262.SmTypedForeign.piece
#print axioms JsProof.Test262.SmTypedForeign.scheme
#print axioms JsProof.Test262.SmTypedForeign.Kind.expression
#print axioms JsProof.Test262.SmTypedForeign.accepts
#print axioms JsProof.Test262.SmTypedForeign.Program
#print axioms JsProof.Test262.SmTypedForeign.parse
#print axioms JsProof.Test262.SmTypedForeign.approved
#print axioms JsProof.Test262.SmTypedForeign.Kind.source
#print axioms JsProof.Test262.SmTypedForeign.foreign
#print axioms JsProof.Test262.SmTypedForeign.initialized
#print axioms JsProof.Test262.SmTypedForeign.origin
#print axioms JsProof.Test262.SmTypedForeign.copied
#print axioms JsProof.Test262.SmTypedForeign.cross
#print axioms JsProof.Test262.SmTypedForeign.Kind.ref
#print axioms JsProof.Test262.SmTypedForeign.first
#print axioms JsProof.Test262.SmTypedForeign.array
#print axioms JsProof.Test262.SmTypedForeign.second
#print axioms JsProof.Test262.SmTypedForeign.pushed
#print axioms JsProof.Test262.SmTypedForeign.kinds
#print axioms JsProof.Test262.SmTypedForeign.Outer
#print axioms JsProof.Test262.SmTypedForeign.outer
#print axioms JsProof.Test262.SmTypedForeign.Traversal
#print axioms JsProof.Test262.SmTypedForeign.traverse
#print axioms JsProof.Test262.SmTypedForeign.sharedRequest
#print axioms JsProof.Test262.SmTypedForeign.shared_buffer
#print axioms JsProof.Test262.SmTypedForeign.slots
#print axioms JsProof.Test262.SmTypedForeign.allocation
#print axioms JsProof.Test262.SmTypedForeign.Kind.parent
#print axioms JsProof.Test262.SmTypedForeign.donor
#print axioms JsProof.Test262.SmTypedForeign.initial
#print axioms JsProof.Test262.SmTypedForeign.locked
#print axioms JsProof.Test262.SmTypedForeign.ready
#print axioms JsProof.Test262.SmTypedForeign.ops
#print axioms JsProof.Test262.SmTypedForeign.Installed
#print axioms JsProof.Test262.SmTypedForeign.setup
#print axioms JsProof.Test262.SmTypedForeign.call
#print axioms JsProof.Test262.SmTypedForeign.Rejects
#print axioms JsProof.Test262.SmTypedForeign.rejects
#print axioms JsProof.Test262.SmTypedForeign.own
#print axioms JsProof.Test262.SmTypedForeign.Copy
#print axioms JsProof.Test262.SmTypedForeign.once
#print axioms JsProof.Test262.SmTypedForeign.Next
#print axioms JsProof.Test262.SmTypedForeign.Row
#print axioms JsProof.Test262.SmTypedForeign.batch
#print axioms JsProof.Test262.SmTypedForeign.row
#print axioms JsProof.Test262.SmTypedForeign.Foreign
#print axioms JsProof.Test262.SmTypedForeign.accepts_iff
#print axioms JsProof.Test262.SmTypedForeign.Runs
#print axioms JsProof.Test262.SmTypedForeign.approved_iff
#print axioms JsProof.Test262.SmTypedForeign.Pass
#print axioms JsProof.Test262.SmTypedForeign.verified
#print axioms JsProof.Test262.SmTypedForeign.Pass.replay
