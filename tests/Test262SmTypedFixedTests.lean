import Test262SmTypedFixed
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmTypedFixed.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved
example : pass false (.set .sealed) ⟨true,false,false,false⟩ 37 = true := by kernel_rfl
example : pass false (.set .sealed) ⟨true,false,true,false⟩ 37 = false := by kernel_rfl
example : pass true (.set .frozen) ⟨false,false,true,true⟩ 17 = true := by kernel_rfl
example : pass true (.set .frozen) ⟨false,false,true,false⟩ 17 = false := by kernel_rfl
example : pass false .prevent ⟨false,false,true,true⟩ 0 = true := by kernel_rfl
example : pass false .prevent ⟨false,false,true,true⟩ 4 = false := by kernel_rfl
example : pass false .prevent ⟨false,false,false,false⟩ 4097 = false := by kernel_rfl

example : inspect "const EMPTY=0;const INLINE_STORAGE=1;const NON_INLINE_STORAGE=3;\n{let ta=new Float32Array(EMPTY);\nObject.seal(ta);\nassert.sameValue(Object.isExtensible(ta),false);assert.sameValue(Objec" = none := by kernel_rfl
example : ((lex "class DetachedInt32Array extends Int32Array{ constructor(...args){super(...args); $DETACHBUFFER(this.buffer);}}").toOption.bind derived).map List.length = some 0 := by kernel_rfl
example : ((lex "class DetachedInt32Array extends Int32Array {constructor(...args){super(args);$DETACHBUFFER(this.buffer);}}").toOption.bind derived) = none := by kernel_rfl
example : ((lex "for(let length of [INLINE_STORAGE,NON_INLINE_STORAGE]){let ta=new DetachedInt32Array(length);\nObject.seal(ta);\nassert.sameValue(Object.isExtensible(ta),false);assert.sameValue(Object.isSealed(ta),true);assert.sameValue(Object.isFrozen(ta),true);}").toOption.bind (readCheck true true "seal")).map (fun z => (z.1.sealed,z.1.frozen,z.2.length)) = some (true,true,0) := by kernel_rfl
example : ((lex "assert.throws(TypeError, ()\n=> object);").toOption.bind (SmClassEnvironments.throws "TypeError")) = none := by kernel_rfl


end JsProof.Test262.SmTypedFixed.Tests

#print axioms JsProof.Test262.SmTypedFixed.keys
#print axioms JsProof.Test262.SmTypedFixed.own
#print axioms JsProof.Test262.SmTypedFixed.define
#print axioms JsProof.Test262.SmTypedFixed.ops
#print axioms JsProof.Test262.SmTypedFixed.Fixed
#print axioms JsProof.Test262.SmTypedFixed.closed
#print axioms JsProof.Test262.SmTypedFixed.enumerated
#print axioms JsProof.Test262.SmTypedFixed.first
#print axioms JsProof.Test262.SmTypedFixed.numeric
#print axioms JsProof.Test262.SmTypedFixed.descriptor
#print axioms JsProof.Test262.SmTypedFixed.refused
#print axioms JsProof.Test262.SmTypedFixed.head_refused
#print axioms JsProof.Test262.SmTypedFixed.trailing
#print axioms JsProof.Test262.SmTypedFixed.check_after
#print axioms JsProof.Test262.SmTypedFixed.nonempty
#print axioms JsProof.Test262.SmTypedFixed.attempted
#print axioms JsProof.Test262.SmTypedFixed.refused_with_state
#print axioms JsProof.Test262.SmTypedFixed.count
#print axioms JsProof.Test262.SmTypedFixed.count_iff
#print axioms JsProof.Test262.SmTypedFixed.noKeys
#print axioms JsProof.Test262.SmTypedFixed.trivially
#print axioms JsProof.Test262.SmTypedFixed.fails
#print axioms JsProof.Test262.SmTypedFixed.answer
#print axioms JsProof.Test262.SmTypedFixed.Final
#print axioms JsProof.Test262.SmTypedFixed.final_iff
#print axioms JsProof.Test262.SmTypedFixed.lex
#print axioms JsProof.Test262.SmTypedFixed.scheme
#print axioms JsProof.Test262.SmTypedFixed.piece
#print axioms JsProof.Test262.SmTypedFixed.Check
#print axioms JsProof.Test262.SmTypedFixed.Pair
#print axioms JsProof.Test262.SmTypedFixed.Program
#print axioms JsProof.Test262.SmTypedFixed.declaration
#print axioms JsProof.Test262.SmTypedFixed.derived
#print axioms JsProof.Test262.SmTypedFixed.observe
#print axioms JsProof.Test262.SmTypedFixed.readCheck
#print axioms JsProof.Test262.SmTypedFixed.both
#print axioms JsProof.Test262.SmTypedFixed.parse
#print axioms JsProof.Test262.SmTypedFixed.capacity
#print axioms JsProof.Test262.SmTypedFixed.snap
#print axioms JsProof.Test262.SmTypedFixed.backing
#print axioms JsProof.Test262.SmTypedFixed.visible
#print axioms JsProof.Test262.SmTypedFixed.startOK
#print axioms JsProof.Test262.SmTypedFixed.Rest
#print axioms JsProof.Test262.SmTypedFixed.rest_iff
#print axioms JsProof.Test262.SmTypedFixed.Created
#print axioms JsProof.Test262.SmTypedFixed.start_iff
#print axioms JsProof.Test262.SmTypedFixed.localView
#print axioms JsProof.Test262.SmTypedFixed.allocated
#print axioms JsProof.Test262.SmTypedFixed.local_node
#print axioms JsProof.Test262.SmTypedFixed.changed
#print axioms JsProof.Test262.SmTypedFixed.changed_exact
#print axioms JsProof.Test262.SmTypedFixed.Check.agrees
#print axioms JsProof.Test262.SmTypedFixed.Observed
#print axioms JsProof.Test262.SmTypedFixed.flag_match
#print axioms JsProof.Test262.SmTypedFixed.agrees_iff
#print axioms JsProof.Test262.SmTypedFixed.pass
#print axioms JsProof.Test262.SmTypedFixed.effect
#print axioms JsProof.Test262.SmTypedFixed.Attempt
#print axioms JsProof.Test262.SmTypedFixed.Attempt.steps
#print axioms JsProof.Test262.SmTypedFixed.effect_ready
#print axioms JsProof.Test262.SmTypedFixed.attempt_iff
#print axioms JsProof.Test262.SmTypedFixed.Attempt.after
#print axioms JsProof.Test262.SmTypedFixed.visits_iff
#print axioms JsProof.Test262.SmTypedFixed.Program.lengths
#print axioms JsProof.Test262.SmTypedFixed.good
#print axioms JsProof.Test262.SmTypedFixed.Group
#print axioms JsProof.Test262.SmTypedFixed.good_iff
#print axioms JsProof.Test262.SmTypedFixed.approved
#print axioms JsProof.Test262.SmTypedFixed.Runs
#print axioms JsProof.Test262.SmTypedFixed.approved_iff
#print axioms JsProof.Test262.SmTypedFixed.Pass
#print axioms JsProof.Test262.SmTypedFixed.verified
#print axioms JsProof.Test262.SmTypedFixed.Pass.replay
