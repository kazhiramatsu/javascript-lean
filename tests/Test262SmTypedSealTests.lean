import Test262SmTypedSeal
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmTypedSeal.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved
example (s : String) : ¬Pass false s := fun bad => nomatch bad.1
example : Block.valid ⟨5,[.add,.prevent,.define .sealed,.ask (some .sealed) false]⟩ = true := by kernel_rfl
example : Block.valid ⟨5,[.add,.prevent,.define .sealed,.ask (some .sealed) true]⟩ = false := by kernel_rfl
example : Block.valid ⟨0,[.add,.prevent,.define .sealed,.ask (some .sealed) true]⟩ = true := by kernel_rfl
example : Block.valid ⟨0,[.add,.prevent,.define .sealed,.ask (some .frozen) true]⟩ = false := by kernel_rfl
example : Block.valid ⟨0,[.add,.prevent,.define .frozen,.ask (some .frozen) true]⟩ = true := by kernel_rfl
example : Block.valid ⟨2,[.add,.refuse .sealed,.newKey]⟩ = true := by kernel_rfl
example : Block.valid ⟨0,[.add,.refuse .sealed,.newKey]⟩ = false := by kernel_rfl
example : Block.valid ⟨1,[.add,.newKey]⟩ = false := by kernel_rfl
example : ((lex "Object.defineProperty(array,\"b\",{configurable:false,writable:true});").toOption.bind (define .frozen)) = none := by kernel_rfl

example : inspect "assert.sameValue(Object.isSealed(new Int32Array(6)),false);\nassert.sameValue(Object.isSealed(new Int32Array(3)),false);\nvar array=new Int32Array(0);\nObject.preventExtensions(array);\nassert.sameValue(Object.isSealed(array),true);\narray=new Int32Array(5);\narray.b=\"test\";\nObject.preventExtensions(array);\nassert.sameValue(Object.isSealed(array),false);\nObject.defineProperty(array,\"b\",{configurable:false});\nassert.sameValue(Object.isSealed(array),false);\narray=new Int32Array(7);\narray.b=\"test\";\nassert.throws(TypeError,()=>Object.seal(array));\nassert.sameValue(Object.isSealed(array),false);\nassert.throws(TypeError,()=>array.c=15);\nassert.sameValue(Object.isFrozen(new Int32Array(6)),false);\nassert.sameValue(Object.isFrozen(new Int32Array(3)),false);\nvar array=new Int32Array(0);\nObject.preventExtensions(array);\nassert.sameValue(Object.isFrozen(array),true);\narray=new Int32Array(0);\narray.b=\"test\";\nassert.sameValue(Object.isFrozen(array),false);\nObject.preventExtensions(array);\nassert.sameValue(Object.isFrozen(array),false);\nObject.defineProperty(array,\"b\",{configurable:false,writable:false});\nassert.sameValue(Object.isFrozen(array),true);\narray=new Int32Array(7);\nassert.throws(TypeError,()=>Object.freeze(array));\nassert.sameValue(Object.isExtensible(array),false);\nassert.sameValue(Object.isFrozen(array),false);\n" = some true := by kernel_rfl

end JsProof.Test262.SmTypedSeal.Tests

#print axioms JsProof.Test262.SmTypedSeal.Field
#print axioms JsProof.Test262.SmTypedSeal.Phase
#print axioms JsProof.Test262.SmTypedSeal.item
#print axioms JsProof.Test262.SmTypedSeal.added
#print axioms JsProof.Test262.SmTypedSeal.encoded
#print axioms JsProof.Test262.SmTypedSeal.obj
#print axioms JsProof.Test262.SmTypedSeal.store
#print axioms JsProof.Test262.SmTypedSeal.start
#print axioms JsProof.Test262.SmTypedSeal.extra
#print axioms JsProof.Test262.SmTypedSeal.stop
#print axioms JsProof.Test262.SmTypedSeal.finalFor
#print axioms JsProof.Test262.SmTypedSeal.node
#print axioms JsProof.Test262.SmTypedSeal.initial
#print axioms JsProof.Test262.SmTypedSeal.kept
#print axioms JsProof.Test262.SmTypedSeal.changed_node
#print axioms JsProof.Test262.SmTypedSeal.closed_node
#print axioms JsProof.Test262.SmTypedSeal.write
#print axioms JsProof.Test262.SmTypedSeal.b_ordinary
#print axioms JsProof.Test262.SmTypedSeal.c_ordinary
#print axioms JsProof.Test262.SmTypedSeal.enters
#print axioms JsProof.Test262.SmTypedSeal.no_new
#print axioms JsProof.Test262.SmTypedSeal.patched
#print axioms JsProof.Test262.SmTypedSeal.holds
#print axioms JsProof.Test262.SmTypedSeal.extension
#print axioms JsProof.Test262.SmTypedSeal.own_b
#print axioms JsProof.Test262.SmTypedSeal.empty
#print axioms JsProof.Test262.SmTypedSeal.tested
#print axioms JsProof.Test262.SmTypedSeal.prevented
#print axioms JsProof.Test262.SmTypedSeal.refused
#print axioms JsProof.Test262.SmTypedSeal.failure_before_b
#print axioms JsProof.Test262.SmTypedSeal.Command
#print axioms JsProof.Test262.SmTypedSeal.inspect
#print axioms JsProof.Test262.SmTypedSeal.query
#print axioms JsProof.Test262.SmTypedSeal.Command.step
#print axioms JsProof.Test262.SmTypedSeal.Effect
#print axioms JsProof.Test262.SmTypedSeal.queried
#print axioms JsProof.Test262.SmTypedSeal.action_iff
#print axioms JsProof.Test262.SmTypedSeal.catches
#print axioms JsProof.Test262.SmTypedSeal.move
#print axioms JsProof.Test262.SmTypedSeal.Handled
#print axioms JsProof.Test262.SmTypedSeal.moves
#print axioms JsProof.Test262.SmTypedSeal.eval
#print axioms JsProof.Test262.SmTypedSeal.Trace
#print axioms JsProof.Test262.SmTypedSeal.trace_iff
#print axioms JsProof.Test262.SmTypedSeal.errors
#print axioms JsProof.Test262.SmTypedSeal.Trace.fresh
#print axioms JsProof.Test262.SmTypedSeal.Block
#print axioms JsProof.Test262.SmTypedSeal.Block.valid
#print axioms JsProof.Test262.SmTypedSeal.Block.Runs
#print axioms JsProof.Test262.SmTypedSeal.block_iff
#print axioms JsProof.Test262.SmTypedSeal.lex
#print axioms JsProof.Test262.SmTypedSeal.scheme
#print axioms JsProof.Test262.SmTypedSeal.piece
#print axioms JsProof.Test262.SmTypedSeal.Program
#print axioms JsProof.Test262.SmTypedSeal.allocation
#print axioms JsProof.Test262.SmTypedSeal.reset
#print axioms JsProof.Test262.SmTypedSeal.check
#print axioms JsProof.Test262.SmTypedSeal.expect
#print axioms JsProof.Test262.SmTypedSeal.direct
#print axioms JsProof.Test262.SmTypedSeal.ask
#print axioms JsProof.Test262.SmTypedSeal.insert
#print axioms JsProof.Test262.SmTypedSeal.prevent
#print axioms JsProof.Test262.SmTypedSeal.define
#print axioms JsProof.Test262.SmTypedSeal.refuse
#print axioms JsProof.Test262.SmTypedSeal.cluster
#print axioms JsProof.Test262.SmTypedSeal.parse
#print axioms JsProof.Test262.SmTypedSeal.traceReady
#print axioms JsProof.Test262.SmTypedSeal.blocks_iff
#print axioms JsProof.Test262.SmTypedSeal.approved
#print axioms JsProof.Test262.SmTypedSeal.Runs
#print axioms JsProof.Test262.SmTypedSeal.approved_iff
#print axioms JsProof.Test262.SmTypedSeal.Pass
#print axioms JsProof.Test262.SmTypedSeal.verified
#print axioms JsProof.Test262.SmTypedSeal.Pass.replay
