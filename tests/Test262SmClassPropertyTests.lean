import Test262SmClassProperty
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmClassProperty.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example : inspect "var key='item';var {[key]:foo}={item:\"first\"};assert.sameValue(foo,\"first\");" = some true := by kernel_rfl
example : inspect "var key='different';var {[key]:foo}={item:\"first\"};assert.sameValue(foo,\"first\");" = some false := by kernel_rfl
example : inspect "var key='item';var {[key]:foo}={item:\"second\"};assert.sameValue(foo,\"first\");" = some false := by kernel_rfl
example : inspect "var key='item';var {[key]:foo}={__proto__:\"first\"};assert.sameValue(foo,\"first\");" = none := by kernel_rfl
example : inspect "class X{static count(){return ++this.hits;}constructor(){}}\nX.hits=5;assert.sameValue(X.count(),6);\nassert.sameValue(X.count instanceof Function,true);assert.sameValue(X.count.length,0);\nassert.sameValue(X.count.bind({hits:17})(),18);" = some true := by kernel_rfl
example : inspect "class X{static count(){return\n++this.hits;}constructor(){}}\nX.hits=5;assert.sameValue(X.count(),6);\nassert.sameValue(X.count instanceof Function,true);assert.sameValue(X.count.length,0);\nassert.sameValue(X.count.bind({hits:17})(),18);" = none := by kernel_rfl
example : inspect "class X{static count(){return + +this.hits;}constructor(){}}\nX.hits=5;assert.sameValue(X.count(),6);\nassert.sameValue(X.count instanceof Function,true);assert.sameValue(X.count.length,0);\nassert.sameValue(X.count.bind({hits:17})(),18);" = none := by kernel_rfl
example : inspect "class X{static count(){return ++this.hits;}constructor(){}}\nX.hits=6;assert.sameValue(X.count(),6);\nassert.sameValue(X.count instanceof Function,true);assert.sameValue(X.count.length,0);\nassert.sameValue(X.count.bind({hits:17})(),18);" = some false := by kernel_rfl
example : inspect "class X{static count(){return ++this.hits;}constructor(){}}\nX.hits=5;assert.sameValue(X.count(),6);\nassert.sameValue(X.count instanceof Function,true);assert.sameValue(X.count.length,1);\nassert.sameValue(X.count.bind({hits:17})(),18);" = some false := by kernel_rfl
example : inspect "class X{static count(){return ++this.hits;}constructor(){}}\nX.hits=5;assert.sameValue(X.count(),6);\nassert.sameValue(X.count instanceof Function,true);assert.sameValue(X.count.length,0);\nassert.sameValue(X.count.bind({hits:18})(),18);" = some false := by kernel_rfl
example : inspect "class X{static count(){return ++this.hits;}constructor(){}}\nX.hits=5;assert.sameValue(X.count(),6);\nassert.sameValue(X.count instanceof Function,true);assert.sameValue(X.count.length,0);\nassert.sameValue(X.count.call({hits:17})(),18);" = none := by kernel_rfl
example : inspect "class X{static count(){return ++this.hits;}constructor(){}}\nX.hits=5;assert.sameValue(X.count(),6);\nassert.sameValue(X.count instanceof Function,true);assert.sameValue(X.count.length,0);\nassert.sameValue(X.count.bind({hits:17})(),18);;" = none := by kernel_rfl

end JsProof.Test262.SmClassProperty.Tests

#print axioms JsProof.Test262.SmClassProperty.piece
#print axioms JsProof.Test262.SmClassProperty.scheme
#print axioms JsProof.Test262.SmClassProperty.lex
#print axioms JsProof.Test262.SmClassProperty.Destructure
#print axioms JsProof.Test262.SmClassProperty.Experiment
#print axioms JsProof.Test262.SmClassProperty.Program
#print axioms JsProof.Test262.SmClassProperty.property
#print axioms JsProof.Test262.SmClassProperty.staticStart
#print axioms JsProof.Test262.SmClassProperty.staticBody
#print axioms JsProof.Test262.SmClassProperty.staticEnd
#print axioms JsProof.Test262.SmClassProperty.methodStart
#print axioms JsProof.Test262.SmClassProperty.method
#print axioms JsProof.Test262.SmClassProperty.parse
#print axioms JsProof.Test262.SmClassProperty.declarations
#print axioms JsProof.Test262.SmClassProperty.initial
#print axioms JsProof.Test262.SmClassProperty.Destructure.literal
#print axioms JsProof.Test262.SmClassProperty.setVar
#print axioms JsProof.Test262.SmClassProperty.set_iff
#print axioms JsProof.Test262.SmClassProperty.bind
#print axioms JsProof.Test262.SmClassProperty.Bound
#print axioms JsProof.Test262.SmClassProperty.bind_iff
#print axioms JsProof.Test262.SmClassProperty.Bound.readback
#print axioms JsProof.Test262.SmClassProperty.hasInstance
#print axioms JsProof.Test262.SmClassProperty.functionRealm
#print axioms JsProof.Test262.SmClassProperty.pair
#print axioms JsProof.Test262.SmClassProperty.fresh_pair
#print axioms JsProof.Test262.SmClassProperty.slot
#print axioms JsProof.Test262.SmClassProperty.inc
#print axioms JsProof.Test262.SmClassProperty.beforeInc
#print axioms JsProof.Test262.SmClassProperty.count
#print axioms JsProof.Test262.SmClassProperty.checked
#print axioms JsProof.Test262.SmClassProperty.Counted
#print axioms JsProof.Test262.SmClassProperty.counted_iff
#print axioms JsProof.Test262.SmClassProperty.Counted.receiver
#print axioms JsProof.Test262.SmClassProperty.instanceOps
#print axioms JsProof.Test262.SmClassProperty.instanceCheck
#print axioms JsProof.Test262.SmClassProperty.InstanceChecked
#print axioms JsProof.Test262.SmClassProperty.instance_iff
#print axioms JsProof.Test262.SmClassProperty.object
#print axioms JsProof.Test262.SmClassProperty.closure
#print axioms JsProof.Test262.SmClassProperty.create
#print axioms JsProof.Test262.SmClassProperty.Captured
#print axioms JsProof.Test262.SmClassProperty.create_iff
#print axioms JsProof.Test262.SmClassProperty.Captured.forwards
#print axioms JsProof.Test262.SmClassProperty.start
#print axioms JsProof.Test262.SmClassProperty.Started
#print axioms JsProof.Test262.SmClassProperty.start_iff
#print axioms JsProof.Test262.SmClassProperty.run
#print axioms JsProof.Test262.SmClassProperty.Round
#print axioms JsProof.Test262.SmClassProperty.round_iff
#print axioms JsProof.Test262.SmClassProperty.approved
#print axioms JsProof.Test262.SmClassProperty.Runs
#print axioms JsProof.Test262.SmClassProperty.approved_iff
#print axioms JsProof.Test262.SmClassProperty.Pass
#print axioms JsProof.Test262.SmClassProperty.verified
#print axioms JsProof.Test262.SmClassProperty.Pass.replay
