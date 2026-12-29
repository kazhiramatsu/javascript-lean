import Test262Uint8Factory
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.Uint8Factory.Tests

open JsProof.Values JsProof.Objects JsProof.Objects.Buffers



open BufferSlots.Read (ascii)

def read (src : String) : Option Program := (lex src).toOption.bind parse
def check (src : String) := (read src).map approved

example : read "var fromBase64=Uint8Array.fromBase64;var noReceiver=fromBase64(\"AQID\");assert.sameValue(Object.getPrototypeOf(noReceiver),Uint8Array.prototype);class Subclass extends Uint8Array{constructor(){throw new Test262Error(\"subclass constructor called\");}}var fromSubclass=Subclass.fromBase64(\"AQA=\");assert.sameValue(Object.getPrototypeOf(fromSubclass),Uint8Array.prototype);" = some ⟨.base64,ascii "AQID",ascii "AQA="⟩ := by kernel_rfl
example : read "var fromHex=Uint8Array.fromHex;var noReceiver=fromHex(\"F0\");assert.sameValue(Object.getPrototypeOf(noReceiver),Uint8Array.prototype);class Subclass extends Uint8Array{constructor(){throw new Test262Error(\"subclass constructor called\");}}var fromSubclass=Subclass.fromHex(\"0045\");assert.sameValue(Object.getPrototypeOf(fromSubclass),Uint8Array.prototype);" = some ⟨.hex,ascii "F0",ascii "0045"⟩ := by kernel_rfl

example : Runs ⟨.base64,ascii "AQID",ascii "AQA="⟩ := approved_iff.mp (by kernel_rfl)
example : Runs ⟨.hex,ascii "F0",ascii "0045"⟩ := approved_iff.mp (by kernel_rfl)
example : Runs ⟨.hex,[],[]⟩ := approved_iff.mp (by kernel_rfl)
example : Runs ⟨.base64,[],[]⟩ := approved_iff.mp (by kernel_rfl)
example : invoke .hex .undef (ascii "F0") = some (.fresh [240]) := by kernel_rfl
example : invoke .base64 (.object 5) (ascii "AQA=") = some (.fresh [1,0]) := by kernel_rfl
example : (trap (derived .hex [6,9])).2.extra.constructed = 1 := by kernel_rfl
example : (finalHeap .base64 [2] [7]).extra.constructed = 0 := by kernel_rfl
example : prototype (derived .hex []) 5 = some 0 := by kernel_rfl
example : prototype (derived .hex []) 6 = some 1 := by kernel_rfl
example : prototype (finalHeap .hex [] []) 7 = some 1 := by kernel_rfl
example : (finalHeap .hex [] []).extra.images = [⟨3,4,[]⟩,⟨7,8,[]⟩] := by kernel_rfl

#guard read "var fromBase64=Uint8Array.fromBase64;var noReceiver=fromBase64(\"AQID\");assert.sameValue(Object.getPrototypeOf(noReceiver),Uint8Array.prototype);class Subclass extends Uint8Array{constructor(){throw new Test262Error(\"subclass constructor called\");}}var fromSubclass=Subclass.fromBase64(\"AQA=\");assert.sameValue(Object.getPrototypeOf(fromSubclass),Uint8Array.prototype);x;" == none
#guard read "var fromBase64=Uint8Array.fromBase64;var noReceiver=fromBase64(\"AQID\");assert.sameValue(Object.getPrototypeOf(noReceiver),Uint8Array.prototype);class Subclass extends Uint8Array{constructor(){throw\nnew Test262Error(\"subclass constructor called\");}}var fromSubclass=Subclass.fromBase64(\"AQA=\");assert.sameValue(Object.getPrototypeOf(fromSubclass),Uint8Array.prototype);" == none
#guard read "var fromBase64=Uint8Array.fromBase64;var noReceiver=fromBase64(\"AQID\");assert.sameValue(Object.getPrototypeOf(noReceiver),Uint8Array.prototype);class Subclass extends Int8Array{constructor(){throw new Test262Error(\"subclass constructor called\");}}var fromSubclass=Subclass.fromBase64(\"AQA=\");assert.sameValue(Object.getPrototypeOf(fromSubclass),Uint8Array.prototype);" == none
#guard read "var fromBase64=Uint8Array.fromBase64;var noReceiver=fromBase64(\"AQID\");assert.sameValue(Object.getPrototypeOf(noReceiver),Uint8Array.prototype);class Subclass extends Uint8Array{different(){throw new Test262Error(\"subclass constructor called\");}}var fromSubclass=Subclass.fromBase64(\"AQA=\");assert.sameValue(Object.getPrototypeOf(fromSubclass),Uint8Array.prototype);" == none
#guard read "var fromBase64=Uint8Array.fromBase64;var noReceiver=fromBase64(\"AQID\");assert.sameValue(Object.getPrototypeOf(noReceiver),Subclass.prototype);class Subclass extends Uint8Array{constructor(){throw new Test262Error(\"subclass constructor called\");}}var fromSubclass=Subclass.fromBase64(\"AQA=\");assert.sameValue(Object.getPrototypeOf(fromSubclass),Uint8Array.prototype);" == none
#guard read "var fromBase64=Uint8Array.fromBase64;var noReceiver=fromBase64(\"AQID\");assert.sameValue(Object.getPrototypeOf(noReceiver),Uint8Array.prototype);class Subclass extends Uint8Array{constructor(){throw new Test262Error(\"subclass constructor called\");}}var fromSubclass=Uint8Array.fromBase64(\"AQA=\");assert.sameValue(Object.getPrototypeOf(fromSubclass),Uint8Array.prototype);" == none
#guard read "var fromBase64=Uint8Array.fromBase64;var noReceiver=fromBase64(\"AQID\");assert.sameValue(Object.getPrototypeOf(noReceiver),Uint8Array.prototype);class Subclass extends Uint8Array{constructor(){throw new Test262Error(\"subclass constructor called\");}}var fromSubclass=Subclass.fromHex(\"AQA=\");assert.sameValue(Object.getPrototypeOf(fromSubclass),Uint8Array.prototype);" == none
#guard read "var fromBase64=Uint8Array.fromBase64;var noReceiver=fromBase64(\"AQID\");assert.sameValue(Object.getPrototypeOf(noReceiver),Uint8Array.prototype);class Subclass extends Uint8Array{constructor(){return new Test262Error(\"subclass constructor called\");}}var fromSubclass=Subclass.fromBase64(\"AQA=\");assert.sameValue(Object.getPrototypeOf(fromSubclass),Uint8Array.prototype);" == none
#guard read "var fromHex=Uint8Array.fromHex;var noReceiver=fromHex(\"F0\");assert.sameValue(Object.getOwnPropertyNames(noReceiver),Uint8Array.prototype);class Subclass extends Uint8Array{constructor(){throw new Test262Error(\"subclass constructor called\");}}var fromSubclass=Subclass.fromHex(\"0045\");assert.sameValue(Object.getPrototypeOf(fromSubclass),Uint8Array.prototype);" == none
#guard read "var fromHex=Uint8Array.fromHex;var noReceiver=Uint8Array.fromHex(\"F0\");assert.sameValue(Object.getPrototypeOf(noReceiver),Uint8Array.prototype);class Subclass extends Uint8Array{constructor(){throw new Test262Error(\"subclass constructor called\");}}var fromSubclass=Subclass.fromHex(\"0045\");assert.sameValue(Object.getPrototypeOf(fromSubclass),Uint8Array.prototype);" == none
#guard check "var fromBase64=Uint8Array.fromBase64;var noReceiver=fromBase64(\"AQID\");assert.sameValue(Object.getPrototypeOf(noReceiver),Uint8Array.prototype);class Subclass extends Uint8Array{constructor(){throw new Test262Error(\"subclass constructor called\");}}var fromSubclass=Subclass.fromBase64(\"A\");assert.sameValue(Object.getPrototypeOf(fromSubclass),Uint8Array.prototype);" == some false
#guard check "var fromBase64=Uint8Array.fromBase64;var noReceiver=fromBase64(\"A?\");assert.sameValue(Object.getPrototypeOf(noReceiver),Uint8Array.prototype);class Subclass extends Uint8Array{constructor(){throw new Test262Error(\"subclass constructor called\");}}var fromSubclass=Subclass.fromBase64(\"AQA=\");assert.sameValue(Object.getPrototypeOf(fromSubclass),Uint8Array.prototype);" == some false
#guard check "var fromHex=Uint8Array.fromHex;var noReceiver=fromHex(\"FF0\");assert.sameValue(Object.getPrototypeOf(noReceiver),Uint8Array.prototype);class Subclass extends Uint8Array{constructor(){throw new Test262Error(\"subclass constructor called\");}}var fromSubclass=Subclass.fromHex(\"0045\");assert.sameValue(Object.getPrototypeOf(fromSubclass),Uint8Array.prototype);" == some false
#guard check "var fromHex=Uint8Array.fromHex;var noReceiver=fromHex(\"F0\");assert.sameValue(Object.getPrototypeOf(noReceiver),Uint8Array.prototype);class Subclass extends Uint8Array{constructor(){throw new Test262Error(\"subclass constructor called\");}}var fromSubclass=Subclass.fromHex(\"004G\");assert.sameValue(Object.getPrototypeOf(fromSubclass),Uint8Array.prototype);" == some false

end JsProof.Test262.Uint8Factory.Tests

#print axioms JsProof.Test262.Uint8Factory.Format
#print axioms JsProof.Test262.Uint8Factory.Format.method
#print axioms JsProof.Test262.Uint8Factory.Format.static
#print axioms JsProof.Test262.Uint8Factory.View
#print axioms JsProof.Test262.Uint8Factory.Memory
#print axioms JsProof.Test262.Uint8Factory.World
#print axioms JsProof.Test262.Uint8Factory.intrinsic
#print axioms JsProof.Test262.Uint8Factory.start
#print axioms JsProof.Test262.Uint8Factory.view
#print axioms JsProof.Test262.Uint8Factory.make
#print axioms JsProof.Test262.Uint8Factory.left
#print axioms JsProof.Test262.Uint8Factory.extend
#print axioms JsProof.Test262.Uint8Factory.derived
#print axioms JsProof.Test262.Uint8Factory.finalHeap
#print axioms JsProof.Test262.Uint8Factory.trap
#print axioms JsProof.Test262.Uint8Factory.prototype
#print axioms JsProof.Test262.Uint8Factory.binding
#print axioms JsProof.Test262.Uint8Factory.inherited
#print axioms JsProof.Test262.Uint8Factory.split
#print axioms JsProof.Test262.Uint8Factory.tested
#print axioms JsProof.Test262.Uint8Factory.distinct
#print axioms JsProof.Test262.Uint8Factory.if_constructed
#print axioms JsProof.Test262.Uint8Factory.invoke
#print axioms JsProof.Test262.Uint8Factory.Factory
#print axioms JsProof.Test262.Uint8Factory.invoke_iff
#print axioms JsProof.Test262.Uint8Factory.independent
#print axioms JsProof.Test262.Uint8Factory.Factory.bytes
#print axioms JsProof.Test262.Uint8Factory.dispatch
#print axioms JsProof.Test262.Uint8Factory.allocate
#print axioms JsProof.Test262.Uint8Factory.receiver_irrelevant
#print axioms JsProof.Test262.Uint8Factory.unchanged
#print axioms JsProof.Test262.Uint8Factory.never_trap
#print axioms JsProof.Test262.Uint8Factory.Program
#print axioms JsProof.Test262.Uint8Factory.Finished
#print axioms JsProof.Test262.Uint8Factory.Runs
#print axioms JsProof.Test262.Uint8Factory.normal
#print axioms JsProof.Test262.Uint8Factory.normal_iff
#print axioms JsProof.Test262.Uint8Factory.approved
#print axioms JsProof.Test262.Uint8Factory.approved_iff
#print axioms JsProof.Test262.Uint8Factory.Finished.equal_inputs
#print axioms JsProof.Test262.Uint8Factory.Read.check
#print axioms JsProof.Test262.Uint8Factory.Read.declaration
#print axioms JsProof.Test262.Uint8Factory.Read.fit
#print axioms JsProof.Test262.Uint8Factory.lex
#print axioms JsProof.Test262.Uint8Factory.parse
#print axioms JsProof.Test262.Uint8Factory.Pass
#print axioms JsProof.Test262.Uint8Factory.verified
#print axioms JsProof.Test262.Uint8Factory.Pass.replay
#print axioms JsProof.Test262.Uint8Factory.Pass.results
