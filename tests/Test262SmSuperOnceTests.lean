import Test262SmSuperOnce
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmSuperOnce.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved
example : enough 2 = true := by kernel_rfl
example : enough (2 ^ 53 + 1) = false := by kernel_rfl
example : enough (2 ^ 53) = true := by kernel_rfl
example : inspect "function init() { this.prop = 17; }class first extends init {constructor(){assert.throws(ReferenceError,()=> this);super();assert.sameValue(this.prop,17);}}assert.sameValue(new first().prop,17);" = some true := by kernel_rfl
example : inspect "function init() { this.prop = 17; }class again extends init {constructor(){super();super();}}assert.throws(ReferenceError, ()=>new again());" = some true := by kernel_rfl
example : inspect "function init() { this.prop = 17; }class repeatIt extends init {constructor(){for (let i=0;i<8;i++){super();}}}assert.throws(ReferenceError, ()=>new repeatIt());" = some true := by kernel_rfl
example : inspect "function init() { this.prop = 17; }class keep extends init {constructor(){super();try {super();} catch (e){}}}assert.sameValue(new keep().prop,17);" = some true := by kernel_rfl
example : inspect "function init() { this.prop = 17; }class first extends init {constructor(){assert.throws(ReferenceError,()=> this);super();assert.sameValue(this.prop,18);}}assert.sameValue(new first().prop,17);" = some false := by kernel_rfl
example : inspect "function init() { this.prop = 17; }class keep extends init {constructor(){super();try {super();} catch (e){}}}assert.sameValue(new keep().prop,18);" = some false := by kernel_rfl
example : inspect "function init() { this.prop = 17; }class repeatIt extends init {constructor(){for (let i=0;i<1;i++){super();}}}assert.throws(ReferenceError, ()=>new repeatIt());" = some false := by kernel_rfl
example : inspect "function init() { this.prop = 17; }class repeatIt extends init {constructor(){for (let i=0;i<0;i++){super();}}}assert.throws(ReferenceError, ()=>new repeatIt());" = some false := by kernel_rfl
example : inspect "function init() { this.prop = 17; }class repeatIt extends init {constructor(){for (let i=0;i<8;i\n++){super();}}}assert.throws(ReferenceError, ()=>new repeatIt());" = none := by kernel_rfl
example : inspect "function init() { this.prop = 17; }class keep extends init {constructor(){super();try {super();} catch (e){throw e;}}}assert.sameValue(new keep().prop,17);" = none := by kernel_rfl
example : inspect "function init() { this.prop = 17; }class again extends init {constructor(){super();super();}}assert.throws(ReferenceError, ()=>new init());" = none := by kernel_rfl
example : inspect "function init() { this.prop = 17; }class again extends init {constructor(){super();super();}}assert.throws(ReferenceError, ()=>new again());class again extends init {constructor(){super();super();}}assert.throws(ReferenceError, ()=>new again());" = none := by kernel_rfl
example : inspect "function init() { this.prop = 17; }class again extends init {constructor(){super();super();}}assert.throws(TypeError, ()=>new again());" = none := by kernel_rfl
example : inspect "function init() { this.prop = 17; }" = none := by kernel_rfl

end JsProof.Test262.SmSuperOnce.Tests

#print axioms JsProof.Test262.SmSuperOnce.body
#print axioms JsProof.Test262.SmSuperOnce.Write
#print axioms JsProof.Test262.SmSuperOnce.body_iff
#print axioms JsProof.Test262.SmSuperOnce.builder
#print axioms JsProof.Test262.SmSuperOnce.Built
#print axioms JsProof.Test262.SmSuperOnce.built_iff
#print axioms JsProof.Test262.SmSuperOnce.Built.effects
#print axioms JsProof.Test262.SmSuperOnce.observe
#print axioms JsProof.Test262.SmSuperOnce.Observed
#print axioms JsProof.Test262.SmSuperOnce.observed_iff
#print axioms JsProof.Test262.SmSuperOnce.lex
#print axioms JsProof.Test262.SmSuperOnce.scheme
#print axioms JsProof.Test262.SmSuperOnce.piece
#print axioms JsProof.Test262.SmSuperOnce.Test
#print axioms JsProof.Test262.SmSuperOnce.Case
#print axioms JsProof.Test262.SmSuperOnce.Program
#print axioms JsProof.Test262.SmSuperOnce.number
#print axioms JsProof.Test262.SmSuperOnce.id
#print axioms JsProof.Test262.SmSuperOnce.ctor
#print axioms JsProof.Test262.SmSuperOnce.compare
#print axioms JsProof.Test262.SmSuperOnce.expect
#print axioms JsProof.Test262.SmSuperOnce.prop
#print axioms JsProof.Test262.SmSuperOnce.finalRead
#print axioms JsProof.Test262.SmSuperOnce.finalThrow
#print axioms JsProof.Test262.SmSuperOnce.check
#print axioms JsProof.Test262.SmSuperOnce.casesFrom
#print axioms JsProof.Test262.SmSuperOnce.parse
#print axioms JsProof.Test262.SmSuperOnce.propKey
#print axioms JsProof.Test262.SmSuperOnce.init
#print axioms JsProof.Test262.SmSuperOnce.linked
#print axioms JsProof.Test262.SmSuperOnce.linked_iff
#print axioms JsProof.Test262.SmSuperOnce.attempt
#print axioms JsProof.Test262.SmSuperOnce.Prepared
#print axioms JsProof.Test262.SmSuperOnce.attempt_iff
#print axioms JsProof.Test262.SmSuperOnce.Super
#print axioms JsProof.Test262.SmSuperOnce.Prepared.first
#print axioms JsProof.Test262.SmSuperOnce.Prepared.again
#print axioms JsProof.Test262.SmSuperOnce.Prepared.fresh
#print axioms JsProof.Test262.SmSuperOnce.duplicate
#print axioms JsProof.Test262.SmSuperOnce.Repeated
#print axioms JsProof.Test262.SmSuperOnce.duplicate_iff
#print axioms JsProof.Test262.SmSuperOnce.Repeated.post
#print axioms JsProof.Test262.SmSuperOnce.early
#print axioms JsProof.Test262.SmSuperOnce.caught
#print axioms JsProof.Test262.SmSuperOnce.caught_here
#print axioms JsProof.Test262.SmSuperOnce.Loop
#print axioms JsProof.Test262.SmSuperOnce.enough
#print axioms JsProof.Test262.SmSuperOnce.enough_iff
#print axioms JsProof.Test262.SmSuperOnce.checkRead
#print axioms JsProof.Test262.SmSuperOnce.finishDuplicate
#print axioms JsProof.Test262.SmSuperOnce.Continuation
#print axioms JsProof.Test262.SmSuperOnce.finish_iff
#print axioms JsProof.Test262.SmSuperOnce.start
#print axioms JsProof.Test262.SmSuperOnce.Begin
#print axioms JsProof.Test262.SmSuperOnce.Body
#print axioms JsProof.Test262.SmSuperOnce.start_iff
#print axioms JsProof.Test262.SmSuperOnce.base
#print axioms JsProof.Test262.SmSuperOnce.parent
#print axioms JsProof.Test262.SmSuperOnce.valid
#print axioms JsProof.Test262.SmSuperOnce.valid_iff
#print axioms JsProof.Test262.SmSuperOnce.child
#print axioms JsProof.Test262.SmSuperOnce.step
#print axioms JsProof.Test262.SmSuperOnce.Step
#print axioms JsProof.Test262.SmSuperOnce.Step.installed
#print axioms JsProof.Test262.SmSuperOnce.step_iff
#print axioms JsProof.Test262.SmSuperOnce.run
#print axioms JsProof.Test262.SmSuperOnce.Trace
#print axioms JsProof.Test262.SmSuperOnce.run_iff
#print axioms JsProof.Test262.SmSuperOnce.Trace.errors
#print axioms JsProof.Test262.SmSuperOnce.approved
#print axioms JsProof.Test262.SmSuperOnce.Runs
#print axioms JsProof.Test262.SmSuperOnce.approved_iff
#print axioms JsProof.Test262.SmSuperOnce.Pass
#print axioms JsProof.Test262.SmSuperOnce.verified
#print axioms JsProof.Test262.SmSuperOnce.Pass.replay
