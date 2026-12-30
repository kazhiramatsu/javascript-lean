import Test262SmSuperDispatch
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmSuperDispatch.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved
example : classify initial 1 = some false := by kernel_rfl
example : classify initial sin = some false := by kernel_rfl
example : classify initial 21 = none := by kernel_rfl
example : inspect "class alpha{constructor(){this.base=13;}}class beta{constructor(){this.base=21;}}class main extends alpha {constructor(){super();}}assert.sameValue(new main().base,13);Object.setPrototypeOf(main,beta);assert.sameValue(new main().base,21);class auto extends alpha {}assert.sameValue(new auto().base,13);Object.setPrototypeOf(auto,beta);assert.sameValue(new auto().base,21);" = some true := by kernel_rfl
example : inspect "class error extends null {constructor(){super();}}assert.throws(TypeError,()=>new error());assert.throws(TypeError,()=>new class extends null {}());" = some true := by kernel_rfl
example : inspect "class alpha{constructor(){}}class manual extends alpha {constructor(){super();}}Object.setPrototypeOf(manual,Math.sin);assert.throws(TypeError,()=>new manual());class blank extends alpha {}Object.setPrototypeOf(manual,Math.sin);assert.throws(TypeError,()=>new manual());" = some true := by kernel_rfl
example : inspect "class alpha{constructor(){this.base=13;}}class beta{constructor(){this.base=21;}}class auto extends alpha {}Object.setPrototypeOf(auto,Math.sin);assert.throws(TypeError,()=>new auto());" = some true := by kernel_rfl
example : inspect "class alpha{constructor(){}}class special extends alpha {constructor(){super();}}Object.setPrototypeOf(special,Math.sin);assert.throws(TypeError,()=>new special());class special extends alpha {}Object.setPrototypeOf(special,Math.sin);assert.throws(TypeError,()=>new special());" = some false := by kernel_rfl
example : inspect "class alpha{constructor(){}}class manual extends alpha {constructor(){super();}}Object.setPrototypeOf(manual,alpha);assert.throws(TypeError,()=>new manual());class blank extends alpha {}Object.setPrototypeOf(manual,alpha);assert.throws(TypeError,()=>new manual());" = some false := by kernel_rfl
example : inspect "class alpha{constructor(){this.base=13;}}class beta{constructor(){this.base=21;}}class main extends alpha {constructor(){super();}}assert.sameValue(new main().base,13);Object.setPrototypeOf(main,beta);assert.sameValue(new main().base,13);class auto extends alpha {}assert.sameValue(new auto().base,13);Object.setPrototypeOf(auto,beta);assert.sameValue(new auto().base,21);" = some false := by kernel_rfl
example : inspect "class alpha{constructor(){this.base=13;}}class beta{constructor(){this.base=21;}}class main extends alpha {constructor(){super();}}assert.sameValue(new main().base,13);Object.setPrototypeOf(main,auto);assert.sameValue(new main().base,21);class auto extends alpha {}assert.sameValue(new auto().base,13);Object.setPrototypeOf(auto,auto);assert.sameValue(new auto().base,21);" = some false := by kernel_rfl
example : inspect "class alpha{constructor(){this.base=13;}}class beta{constructor(){this.base=21;}}class main extends missing {constructor(){super();}}assert.sameValue(new main().base,13);Object.setPrototypeOf(main,beta);assert.sameValue(new main().base,21);class auto extends alpha {}assert.sameValue(new auto().base,13);Object.setPrototypeOf(auto,beta);assert.sameValue(new auto().base,21);" = some false := by kernel_rfl
example : inspect "class alpha{constructor(){this.base=13;}}class beta{constructor(){this.base=21;}}class main extends alpha {constructor(){super();}}assert.sameValue(new main().other,13);Object.setPrototypeOf(main,beta);assert.sameValue(new main().base,21);class auto extends alpha {}assert.sameValue(new auto().base,13);Object.setPrototypeOf(auto,beta);assert.sameValue(new auto().base,21);" = none := by kernel_rfl
example : inspect "class alpha{constructor(){this.base=13;}}class beta{constructor(){this.base=21;}}" = some false := by kernel_rfl
example : inspect "class error extends null {constructor(){super();}}assert.throws(ReferenceError,()=>new error());assert.throws(TypeError,()=>new class extends null {}());" = none := by kernel_rfl
example : inspect "class error extends null {constructor(){super();}}assert.throws(TypeError,()\n=>new error());assert.throws(TypeError,()=>new class extends null {}());" = none := by kernel_rfl
example : inspect "class error extends null {constructor(){super();}}assert.throws(TypeError,()=>new error());assert.throws(TypeError,()=>new class extends null {}());after()" = none := by kernel_rfl
example : inspect "class alpha{constructor(){this.base=9007199254740993;}}class beta{constructor(){this.base=21;}}class main extends alpha {constructor(){super();}}assert.sameValue(new main().base,13);Object.setPrototypeOf(main,beta);assert.sameValue(new main().base,21);class auto extends alpha {}assert.sameValue(new auto().base,13);Object.setPrototypeOf(auto,beta);assert.sameValue(new auto().base,21);" = none := by kernel_rfl

end JsProof.Test262.SmSuperDispatch.Tests

#print axioms JsProof.Test262.SmSuperDispatch.Form
#print axioms JsProof.Test262.SmSuperDispatch.Error
#print axioms JsProof.Test262.SmSuperDispatch.Reply
#print axioms JsProof.Test262.SmSuperDispatch.Receipt
#print axioms JsProof.Test262.SmSuperDispatch.Arguments
#print axioms JsProof.Test262.SmSuperDispatch.Plan
#print axioms JsProof.Test262.SmSuperDispatch.lookup
#print axioms JsProof.Test262.SmSuperDispatch.build
#print axioms JsProof.Test262.SmSuperDispatch.bindThis
#print axioms JsProof.Test262.SmSuperDispatch.ops
#print axioms JsProof.Test262.SmSuperDispatch.supplied
#print axioms JsProof.Test262.SmSuperDispatch.forward
#print axioms JsProof.Test262.SmSuperDispatch.Forward
#print axioms JsProof.Test262.SmSuperDispatch.forward_iff
#print axioms JsProof.Test262.SmSuperDispatch.invoke
#print axioms JsProof.Test262.SmSuperDispatch.Invoked
#print axioms JsProof.Test262.SmSuperDispatch.invoke_iff
#print axioms JsProof.Test262.SmSuperDispatch.lookup_success
#print axioms JsProof.Test262.SmSuperDispatch.lookup_at
#print axioms JsProof.Test262.SmSuperDispatch.Resolves
#print axioms JsProof.Test262.SmSuperDispatch.resolved
#print axioms JsProof.Test262.SmSuperDispatch.nonconstructor
#print axioms JsProof.Test262.SmSuperDispatch.binding
#print axioms JsProof.Test262.SmSuperDispatch.build_success
#print axioms JsProof.Test262.SmSuperDispatch.receives
#print axioms JsProof.Test262.SmSuperDispatch.forwards
#print axioms JsProof.Test262.SmSuperDispatch.lex
#print axioms JsProof.Test262.SmSuperDispatch.scheme
#print axioms JsProof.Test262.SmSuperDispatch.piece
#print axioms JsProof.Test262.SmSuperDispatch.Action
#print axioms JsProof.Test262.SmSuperDispatch.Program
#print axioms JsProof.Test262.SmSuperDispatch.id
#print axioms JsProof.Test262.SmSuperDispatch.number
#print axioms JsProof.Test262.SmSuperDispatch.baseBody
#print axioms JsProof.Test262.SmSuperDispatch.parent
#print axioms JsProof.Test262.SmSuperDispatch.classDecl
#print axioms JsProof.Test262.SmSuperDispatch.setter
#print axioms JsProof.Test262.SmSuperDispatch.raises
#print axioms JsProof.Test262.SmSuperDispatch.inspect
#print axioms JsProof.Test262.SmSuperDispatch.read
#print axioms JsProof.Test262.SmSuperDispatch.actions
#print axioms JsProof.Test262.SmSuperDispatch.parse
#print axioms JsProof.Test262.SmSuperDispatch.Flavor
#print axioms JsProof.Test262.SmSuperDispatch.Binding
#print axioms JsProof.Test262.SmSuperDispatch.RealmState
#print axioms JsProof.Test262.SmSuperDispatch.sin
#print axioms JsProof.Test262.SmSuperDispatch.initial
#print axioms JsProof.Test262.SmSuperDispatch.RealmState.lookup
#print axioms JsProof.Test262.SmSuperDispatch.RealmState.base
#print axioms JsProof.Test262.SmSuperDispatch.RealmState.derived
#print axioms JsProof.Test262.SmSuperDispatch.RealmState.insert
#print axioms JsProof.Test262.SmSuperDispatch.inserted
#print axioms JsProof.Test262.SmSuperDispatch.classify
#print axioms JsProof.Test262.SmSuperDispatch.bad_iff
#print axioms JsProof.Test262.SmSuperDispatch.heritage
#print axioms JsProof.Test262.SmSuperDispatch.reference
#print axioms JsProof.Test262.SmSuperDispatch.inheritFrom
#print axioms JsProof.Test262.SmSuperDispatch.inherits_iff
#print axioms JsProof.Test262.SmSuperDispatch.null_parent
#print axioms JsProof.Test262.SmSuperDispatch.update
#print axioms JsProof.Test262.SmSuperDispatch.Changed
#print axioms JsProof.Test262.SmSuperDispatch.update_iff
#print axioms JsProof.Test262.SmSuperDispatch.Changed.current
#print axioms JsProof.Test262.SmSuperDispatch.Changed.other
#print axioms JsProof.Test262.SmSuperDispatch.Changed.target
#print axioms JsProof.Test262.SmSuperDispatch.proposal
#print axioms JsProof.Test262.SmSuperDispatch.reparent
#print axioms JsProof.Test262.SmSuperDispatch.Reparented
#print axioms JsProof.Test262.SmSuperDispatch.reparent_iff
#print axioms JsProof.Test262.SmSuperDispatch.body
#print axioms JsProof.Test262.SmSuperDispatch.BodyEffect
#print axioms JsProof.Test262.SmSuperDispatch.body_iff
#print axioms JsProof.Test262.SmSuperDispatch.baseBuild
#print axioms JsProof.Test262.SmSuperDispatch.Built
#print axioms JsProof.Test262.SmSuperDispatch.built_iff
#print axioms JsProof.Test262.SmSuperDispatch.Built.effects
#print axioms JsProof.Test262.SmSuperDispatch.plan
#print axioms JsProof.Test262.SmSuperDispatch.reached
#print axioms JsProof.Test262.SmSuperDispatch.use
#print axioms JsProof.Test262.SmSuperDispatch.dispatch
#print axioms JsProof.Test262.SmSuperDispatch.caught
#print axioms JsProof.Test262.SmSuperDispatch.raisesType
#print axioms JsProof.Test262.SmSuperDispatch.Rejects
#print axioms JsProof.Test262.SmSuperDispatch.use_errors
#print axioms JsProof.Test262.SmSuperDispatch.reject_iff
#print axioms JsProof.Test262.SmSuperDispatch.Rejects.reason
#print axioms JsProof.Test262.SmSuperDispatch.measured
#print axioms JsProof.Test262.SmSuperDispatch.compare
#print axioms JsProof.Test262.SmSuperDispatch.Observed
#print axioms JsProof.Test262.SmSuperDispatch.unchanged
#print axioms JsProof.Test262.SmSuperDispatch.observed_iff
#print axioms JsProof.Test262.SmSuperDispatch.free
#print axioms JsProof.Test262.SmSuperDispatch.step
#print axioms JsProof.Test262.SmSuperDispatch.Step
#print axioms JsProof.Test262.SmSuperDispatch.step_iff
#print axioms JsProof.Test262.SmSuperDispatch.cost
#print axioms JsProof.Test262.SmSuperDispatch.Step.effects
#print axioms JsProof.Test262.SmSuperDispatch.run
#print axioms JsProof.Test262.SmSuperDispatch.Steps
#print axioms JsProof.Test262.SmSuperDispatch.run_iff
#print axioms JsProof.Test262.SmSuperDispatch.probes
#print axioms JsProof.Test262.SmSuperDispatch.Steps.count
#print axioms JsProof.Test262.SmSuperDispatch.approved
#print axioms JsProof.Test262.SmSuperDispatch.Runs
#print axioms JsProof.Test262.SmSuperDispatch.approved_iff
#print axioms JsProof.Test262.SmSuperDispatch.Runs.nonempty
#print axioms JsProof.Test262.SmSuperDispatch.Runs.unique
#print axioms JsProof.Test262.SmSuperDispatch.Pass
#print axioms JsProof.Test262.SmSuperDispatch.verified
#print axioms JsProof.Test262.SmSuperDispatch.Pass.replay
