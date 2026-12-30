import Test262SmStrictReceiver
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmStrictReceiver.Tests

open JsProof.Values


def inspect (mode : Bool) (s : String) := ((lex s).toOption.bind parse).map (approved mode)

example : inspect false "function strict(){\"use strict\";return this;}function lenient(){return this;}var obj={};assert.sameValue(strict.call(8),8);assert.sameValue(lenient.bind(12)() instanceof Number,true);assert.sameValue(new lenient() instanceof Object,true);var lenientString=\"lenient\";String.prototype.lenient=lenient;assert.sameValue(\"a\"[lenientString]() instanceof String,true);" = some true := by kernel_rfl
example : inspect true "function strict(){\"use strict\";return this;}function lenient(){return this;}var obj={};assert.sameValue(strict.call(8),8);assert.sameValue(lenient.bind(12)() instanceof Number,true);assert.sameValue(new lenient() instanceof Object,true);var lenientString=\"lenient\";String.prototype.lenient=lenient;assert.sameValue(\"a\"[lenientString]() instanceof String,true);" = some false := by kernel_rfl
example : inspect false "function strict(){\"use strict\";return this;}function lenient(){return this;}var obj={};assert.sameValue(strict.call(null),null);assert.sameValue(strict.call(undefined),undefined);assert.sameValue(strict.call(obj),obj);" = some true := by kernel_rfl
example : inspect false "function strict(){\"use strict\";return this;}function lenient(){return this;}var obj={};assert.sameValue(lenient.call(null),this);" = some true := by kernel_rfl
example : inspect true "function strict(){\"use strict\";return this;}function lenient(){return this;}var obj={};assert.sameValue(lenient.call(undefined),this);" = some false := by kernel_rfl
example : inspect false "function strict(){\"use strict\";return this;}function lenient(){return this;}var obj={};assert.sameValue(strict.bind(false)(),false);assert.sameValue(lenient.bind(null)(),this);" = some true := by kernel_rfl
example : inspect false "function strict(){\"use strict\";return this;}function lenient(){return this;}var obj={};var strictString=\"strict\"; Boolean.prototype.strict=strict;assert.sameValue(false.strict(),false);assert.sameValue(false[strictString](),false);" = some true := by kernel_rfl
example : inspect false "function strict(){\"use strict\";return this;}function lenient(){return this;}var obj={};Number.prototype.strict=strict;assert.sameValue((65).strict(),65);" = some true := by kernel_rfl
example : inspect false "function strict(){\"use strict\";return this;}function lenient(){return this;}var obj={};Number.prototype.strict=strict;assert.sameValue((65)[strictString](),65);" = some false := by kernel_rfl
example : inspect false "function strict(){\"use strict\";return this;}function lenient(){return this;}var obj={};assert.sameValue(false.strict(),false);" = some false := by kernel_rfl
example : inspect false "function strict(){\"use strict\";return this;}function lenient(){return this;}var obj={};assert.sameValue(new strict() instanceof Boolean,false);" = some true := by kernel_rfl
example : inspect false "function strict(){\"use strict\";return this;}function lenient(){return this;}var obj={};assert.sameValue(new strict() instanceof Number,true);" = some false := by kernel_rfl
example : inspect true "function f(){ \"use strict\";return !this;}assert.sameValue(f.call(0),true);" = some true := by kernel_rfl
example : inspect true "function f(){ \"use strict\";return !this;}assert.sameValue(f.call(obj),true);" = some false := by kernel_rfl
example : inspect false "function f(){ \"use strict\";return !this;}assert.sameValue(f.bind(\"str\")(),false);" = some true := by kernel_rfl
example : inspect false "var calleeThisFun=function calleeThisFun(recurring){if(recurring)return this;return calleeThisFun(true);};assert.sameValue(calleeThisFun(false),this);" = some true := by kernel_rfl
example : inspect true "var calleeThisFun=function calleeThisFun(recurring){if(recurring)return this;return calleeThisFun(true);};assert.sameValue(calleeThisFun(false),undefined);" = some true := by kernel_rfl
example : inspect false "var calleeThisStrictFun=function calleeThisStrictFun(recurring){'use strict';if(recurring)return this;return calleeThisStrictFun(true);};assert.sameValue(calleeThisStrictFun(false),this);" = some false := by kernel_rfl
example : inspect false "var calleeThisStrictFun=function calleeThisStrictFun(recurring){'use strict';if(recurring)return this;return calleeThisStrictFun(true);};assert.sameValue(calleeThisStrictFun(false),undefined);" = some true := by kernel_rfl
example : inspect false "var calleeThisStrictFun=function calleeThisStrictFun(recurring){'use strict';if(recurring)return this;return calleeThisStrictFun(false);};assert.sameValue(calleeThisStrictFun(false),undefined);" = none := by kernel_rfl
example : inspect true "function strict(){\"use\\x20strict\";return this;}function lenient(){return this;}var obj={};assert.sameValue(strict.call(1),1);" = none := by kernel_rfl
example : inspect true "function strict(){\"use strict\";return\nthis;}function lenient(){return this;}var obj={};assert.sameValue(strict.call(1),1);" = none := by kernel_rfl
example : inspect false "function strict(){\"use strict\";return this;}function lenient(){return this;}var obj={};assert.sameValue(strict.bind(42)(42),42);" = none := by kernel_rfl
example : inspect false "function strict(){\"use strict\";return this;}function lenient(){return this;}var obj={};assert.sameValue(strict.call(1),1);f();" = none := by kernel_rfl
example : inspect false "function strict(){\"use strict\";return this;}function lenient(){return this;}var obj={};" = some false := by kernel_rfl

end JsProof.Test262.SmStrictReceiver.Tests

#print axioms JsProof.Test262.SmStrictReceiver.lex
#print axioms JsProof.Test262.SmStrictReceiver.piece
#print axioms JsProof.Test262.SmStrictReceiver.scheme
#print axioms JsProof.Test262.SmStrictReceiver.Kind
#print axioms JsProof.Test262.SmStrictReceiver.Target
#print axioms JsProof.Test262.SmStrictReceiver.Target.name
#print axioms JsProof.Test262.SmStrictReceiver.Target.strictBody
#print axioms JsProof.Test262.SmStrictReceiver.Target.recursive
#print axioms JsProof.Test262.SmStrictReceiver.Target.mode
#print axioms JsProof.Test262.SmStrictReceiver.Argument
#print axioms JsProof.Test262.SmStrictReceiver.Path
#print axioms JsProof.Test262.SmStrictReceiver.Observation
#print axioms JsProof.Test262.SmStrictReceiver.Instruction
#print axioms JsProof.Test262.SmStrictReceiver.Program
#print axioms JsProof.Test262.SmStrictReceiver.target
#print axioms JsProof.Test262.SmStrictReceiver.kind
#print axioms JsProof.Test262.SmStrictReceiver.arg
#print axioms JsProof.Test262.SmStrictReceiver.ordinary
#print axioms JsProof.Test262.SmStrictReceiver.aliasName
#print axioms JsProof.Test262.SmStrictReceiver.directive
#print axioms JsProof.Test262.SmStrictReceiver.declaration
#print axioms JsProof.Test262.SmStrictReceiver.recurring
#print axioms JsProof.Test262.SmStrictReceiver.varDecl
#print axioms JsProof.Test262.SmStrictReceiver.install
#print axioms JsProof.Test262.SmStrictReceiver.explicit
#print axioms JsProof.Test262.SmStrictReceiver.base
#print axioms JsProof.Test262.SmStrictReceiver.form
#print axioms JsProof.Test262.SmStrictReceiver.predicate
#print axioms JsProof.Test262.SmStrictReceiver.observe
#print axioms JsProof.Test262.SmStrictReceiver.instruction
#print axioms JsProof.Test262.SmStrictReceiver.parseAux
#print axioms JsProof.Test262.SmStrictReceiver.parse
#print axioms JsProof.Test262.SmStrictReceiver.Store
#print axioms JsProof.Test262.SmStrictReceiver.global
#print axioms JsProof.Test262.SmStrictReceiver.objectId
#print axioms JsProof.Test262.SmStrictReceiver.Kind.proto
#print axioms JsProof.Test262.SmStrictReceiver.Kind.ctor
#print axioms JsProof.Test262.SmStrictReceiver.Target.id
#print axioms JsProof.Test262.SmStrictReceiver.proto
#print axioms JsProof.Test262.SmStrictReceiver.box
#print axioms JsProof.Test262.SmStrictReceiver.calls
#print axioms JsProof.Test262.SmStrictReceiver.ordinaryObj
#print axioms JsProof.Test262.SmStrictReceiver.prototypeKey
#print axioms JsProof.Test262.SmStrictReceiver.constructor
#print axioms JsProof.Test262.SmStrictReceiver.builtin
#print axioms JsProof.Test262.SmStrictReceiver.functionPrototype
#print axioms JsProof.Test262.SmStrictReceiver.initial
#print axioms JsProof.Test262.SmStrictReceiver.parent
#print axioms JsProof.Test262.SmStrictReceiver.prototype
#print axioms JsProof.Test262.SmStrictReceiver.types
#print axioms JsProof.Test262.SmStrictReceiver.constructors
#print axioms JsProof.Test262.SmStrictReceiver.instanceTest
#print axioms JsProof.Test262.SmStrictReceiver.Observed
#print axioms JsProof.Test262.SmStrictReceiver.observed
#print axioms JsProof.Test262.SmStrictReceiver.fixed
#print axioms JsProof.Test262.SmStrictReceiver.Observed.chain
#print axioms JsProof.Test262.SmStrictReceiver.enter
#print axioms JsProof.Test262.SmStrictReceiver.bound
#print axioms JsProof.Test262.SmStrictReceiver.Route
#print axioms JsProof.Test262.SmStrictReceiver.invoke
#print axioms JsProof.Test262.SmStrictReceiver.bound_receiver
#print axioms JsProof.Test262.SmStrictReceiver.Frame
#print axioms JsProof.Test262.SmStrictReceiver.invoke_iff
#print axioms JsProof.Test262.SmStrictReceiver.Frame.exact
#print axioms JsProof.Test262.SmStrictReceiver.Frame.fresh
#print axioms JsProof.Test262.SmStrictReceiver.recv
#print axioms JsProof.Test262.SmStrictReceiver.recv_iff
#print axioms JsProof.Test262.SmStrictReceiver.recur
#print axioms JsProof.Test262.SmStrictReceiver.recurs
#print axioms JsProof.Test262.SmStrictReceiver.body
#print axioms JsProof.Test262.SmStrictReceiver.construct
#print axioms JsProof.Test262.SmStrictReceiver.constructed
#print axioms JsProof.Test262.SmStrictReceiver.Scope
#print axioms JsProof.Test262.SmStrictReceiver.Argument.value
#print axioms JsProof.Test262.SmStrictReceiver.resolves
#print axioms JsProof.Test262.SmStrictReceiver.resolved
#print axioms JsProof.Test262.SmStrictReceiver.via
#print axioms JsProof.Test262.SmStrictReceiver.Dispatched
#print axioms JsProof.Test262.SmStrictReceiver.dispatched
#print axioms JsProof.Test262.SmStrictReceiver.send
#print axioms JsProof.Test262.SmStrictReceiver.Method
#print axioms JsProof.Test262.SmStrictReceiver.sent
#print axioms JsProof.Test262.SmStrictReceiver.Method.reboxed
#print axioms JsProof.Test262.SmStrictReceiver.applyPath
#print axioms JsProof.Test262.SmStrictReceiver.Entry
#print axioms JsProof.Test262.SmStrictReceiver.entered
#print axioms JsProof.Test262.SmStrictReceiver.result
#print axioms JsProof.Test262.SmStrictReceiver.inspect
#print axioms JsProof.Test262.SmStrictReceiver.Checked
#print axioms JsProof.Test262.SmStrictReceiver.checked
#print axioms JsProof.Test262.SmStrictReceiver.State
#print axioms JsProof.Test262.SmStrictReceiver.start
#print axioms JsProof.Test262.SmStrictReceiver.step
#print axioms JsProof.Test262.SmStrictReceiver.Step
#print axioms JsProof.Test262.SmStrictReceiver.stepped
#print axioms JsProof.Test262.SmStrictReceiver.run
#print axioms JsProof.Test262.SmStrictReceiver.Steps
#print axioms JsProof.Test262.SmStrictReceiver.steps
#print axioms JsProof.Test262.SmStrictReceiver.Steps.each
#print axioms JsProof.Test262.SmStrictReceiver.isProbe
#print axioms JsProof.Test262.SmStrictReceiver.approved
#print axioms JsProof.Test262.SmStrictReceiver.Runs
#print axioms JsProof.Test262.SmStrictReceiver.approved_iff
#print axioms JsProof.Test262.SmStrictReceiver.Pass
#print axioms JsProof.Test262.SmStrictReceiver.verified
#print axioms JsProof.Test262.SmStrictReceiver.both
#print axioms JsProof.Test262.SmStrictReceiver.Pass.replay
