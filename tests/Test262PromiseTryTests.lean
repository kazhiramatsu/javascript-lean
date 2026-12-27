import Test262Reflexivity
import Test262PromiseTry
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.PromiseTry.Tests

private def verdict (src : String) : String := Id.run do
  let .ok input := lexAll src | return "unsupported"
  let some f := parse input | return "unsupported"
  let some (done,s) := f.run | return "blocked"
  if f.check && done && s.complete then return "passed"
  if !done && !s.world.host.checks then return "failed"
  return "incomplete"

private def src_primitives := "assert.throws(TypeError,function(){Promise.try.call(null);});assert.throws(TypeError,function(){Promise.try.call(undefined);});assert.throws(TypeError,function(){Promise.try.call(false);});assert.throws(TypeError,function(){Promise.try.call(0);});assert.throws(TypeError,function(){Promise.try.call('x');});assert.throws(TypeError,function(){Promise.try.call(Symbol());});"
theorem primitives : verdict src_primitives = "passed" := by kernel_rfl

private def src_evalTypeError := "assert.throws(TypeError,function(){Promise.try.call(eval);});"
theorem evalTypeError : verdict src_evalTypeError = "passed" := by kernel_rfl

private def src_validCustom := "var CustomPromise=function(){throw new Test262Error();};assert.throws(Test262Error,function(){Promise.try.call(CustomPromise,function(){});});"
theorem validCustom : verdict src_validCustom = "passed" := by kernel_rfl

private def src_differentConstructor := "var CustomPromise=function(){throw new Test262Error();};assert.throws(TypeError,function(){Promise.try.call(CustomPromise,function(){});});"
theorem differentConstructor : verdict src_differentConstructor = "failed" := by kernel_rfl

private def src_primitiveExpectedTest := "assert.throws(Test262Error,function(){Promise.try.call(false);});"
theorem primitiveExpectedTest : verdict src_primitiveExpectedTest = "failed" := by kernel_rfl

private def src_stopAtSecond := "assert.throws(TypeError,function(){Promise.try.call(0);});assert.throws(Test262Error,function(){Promise.try.call(eval);});assert.throws(TypeError,function(){Promise.try.call(null);});"
theorem stopAtSecond : verdict src_stopAtSecond = "failed" := by kernel_rfl

private def src_baseIdentity := "var instance=Promise.try(function(){});assert.sameValue(instance.constructor,Promise);assert.sameValue(instance instanceof Promise,true);"
theorem baseIdentity : verdict src_baseIdentity = "passed" := by kernel_rfl

private def src_baseInverse := "var instance=Promise.try(function(){});assert.sameValue(instance.constructor,Promise);assert.sameValue(instance instanceof Promise,false);"
theorem baseInverse : verdict src_baseInverse = "failed" := by kernel_rfl

private def src_subDerived := "var executor=null;var callCount=0;class SubPromise extends Promise{constructor(a){super(a);executor=a;callCount+=1;}}var instance=Promise.try.call(SubPromise,function(){});assert.sameValue(instance.constructor,SubPromise);assert.sameValue(instance instanceof SubPromise,true);assert.sameValue(callCount,1);assert.sameValue(typeof executor,'function');"
theorem subDerived : verdict src_subDerived = "passed" := by kernel_rfl

private def src_subInherits := "var executor=null;var callCount=0;class SubPromise extends Promise{constructor(a){super(a);executor=a;callCount+=1;}}var instance=Promise.try.call(SubPromise,function(){});assert.sameValue(instance.constructor,SubPromise);assert.sameValue(instance instanceof Promise,true);assert.sameValue(callCount,1);assert.sameValue(typeof executor,'function');"
theorem subInherits : verdict src_subInherits = "passed" := by kernel_rfl

private def src_wrongConstructor := "var executor=null;var callCount=0;class SubPromise extends Promise{constructor(a){super(a);executor=a;callCount+=1;}}var instance=Promise.try.call(SubPromise,function(){});assert.sameValue(instance.constructor,Promise);assert.sameValue(instance instanceof SubPromise,true);assert.sameValue(callCount,1);assert.sameValue(typeof executor,'function');"
theorem wrongConstructor : verdict src_wrongConstructor = "failed" := by kernel_rfl

private def src_wrongPrototype := "var executor=null;var callCount=0;class SubPromise extends Promise{constructor(a){super(a);executor=a;callCount+=1;}}var instance=Promise.try.call(SubPromise,function(){});assert.sameValue(instance.constructor,SubPromise);assert.sameValue(instance instanceof Promise,false);assert.sameValue(callCount,1);assert.sameValue(typeof executor,'function');"
theorem wrongPrototype : verdict src_wrongPrototype = "failed" := by kernel_rfl

private def src_wrongCount := "var executor=null;var callCount=0;class SubPromise extends Promise{constructor(a){super(a);executor=a;callCount+=1;}}var instance=Promise.try.call(SubPromise,function(){});assert.sameValue(instance.constructor,SubPromise);assert.sameValue(instance instanceof SubPromise,true);assert.sameValue(callCount,2);assert.sameValue(typeof executor,'function');"
theorem wrongCount : verdict src_wrongCount = "failed" := by kernel_rfl

private def src_wrongKind := "var executor=null;var callCount=0;class SubPromise extends Promise{constructor(a){super(a);executor=a;callCount+=1;}}var instance=Promise.try.call(SubPromise,function(){});assert.sameValue(instance.constructor,SubPromise);assert.sameValue(instance instanceof SubPromise,true);assert.sameValue(callCount,1);assert.sameValue(typeof executor,'object');"
theorem wrongKind : verdict src_wrongKind = "failed" := by kernel_rfl

private def src_overrun := "var executor=null;var callCount=0;class SubPromise extends Promise{constructor(a){super(a);executor=a;callCount+=1;}}var instance=Promise.try.call(SubPromise,function(){});assert.sameValue(instance.constructor,SubPromise);assert.sameValue(instance instanceof SubPromise,true);assert.sameValue(callCount,9007199254740991);assert.sameValue(typeof executor,'function');"
theorem overrun : verdict src_overrun = "failed" := by kernel_rfl

private def src_unobserved := "var instance=Promise.try(function(){});"
theorem unobserved : verdict src_unobserved = "unsupported" := by kernel_rfl

private def src_missingCallback := "var instance=Promise.try();assert.sameValue(instance.constructor,Promise);assert.sameValue(instance instanceof Promise,true);"
theorem missingCallback : verdict src_missingCallback = "unsupported" := by kernel_rfl

private def src_badCallback := "var instance=Promise.try(function(){throw 1});assert.sameValue(instance.constructor,Promise);assert.sameValue(instance instanceof Promise,true);"
theorem badCallback : verdict src_badCallback = "unsupported" := by kernel_rfl

private def src_boundEval := "assert.throws(TypeError,function(){Promise.try.call(eval.bind(null));});"
theorem boundEval : verdict src_boundEval = "unsupported" := by kernel_rfl

private def src_customNoDecl := "assert.throws(TypeError,function(){Promise.try.call(CustomPromise,function(){});});"
theorem customNoDecl : verdict src_customNoDecl = "unsupported" := by kernel_rfl

private def src_wrongThrow := "var CustomPromise=function(){throw new Error();};assert.throws(Test262Error,function(){Promise.try.call(CustomPromise,function(){});});"
theorem wrongThrow : verdict src_wrongThrow = "unsupported" := by kernel_rfl

private def src_lineAfterThrow := "var CustomPromise=function(){throw/*\n*/new Test262Error();};assert.throws(Test262Error,function(){Promise.try.call(CustomPromise,function(){});});"
theorem lineAfterThrow : verdict src_lineAfterThrow = "unsupported" := by kernel_rfl

private def src_starArgument := "assert.throws(TypeError,function(){Promise.try.call(...[]);});"
theorem starArgument : verdict src_starArgument = "unsupported" := by kernel_rfl

private def src_innerEval := "assert.throws(TypeError,function(){Promise.try.call(eval());});"
theorem innerEval : verdict src_innerEval = "unsupported" := by kernel_rfl

private def src_ctorMissingAssignment := "var executor=null;var callCount=0;class SubPromise extends Promise{constructor(a){super(a);callCount+=1;}}var instance=Promise.try.call(SubPromise,function(){});assert.sameValue(instance.constructor,SubPromise);assert.sameValue(instance instanceof SubPromise,true);assert.sameValue(callCount,1);assert.sameValue(typeof executor,'function');"
theorem ctorMissingAssignment : verdict src_ctorMissingAssignment = "unsupported" := by kernel_rfl

private def src_superArgument := "var executor=null;var callCount=0;class SubPromise extends Promise{constructor(a){super(null);executor=a;callCount+=1;}}var instance=Promise.try.call(SubPromise,function(){});assert.sameValue(instance.constructor,SubPromise);assert.sameValue(instance instanceof SubPromise,true);assert.sameValue(callCount,1);assert.sameValue(typeof executor,'function');"
theorem superArgument : verdict src_superArgument = "unsupported" := by kernel_rfl

private def src_reordered := "var executor=null;var callCount=0;class SubPromise extends Promise{constructor(a){super(a);callCount+=1;executor=a;}}var instance=Promise.try.call(SubPromise,function(){});assert.sameValue(instance.constructor,SubPromise);assert.sameValue(instance instanceof SubPromise,true);assert.sameValue(callCount,1);assert.sameValue(typeof executor,'function');"
theorem reordered : verdict src_reordered = "unsupported" := by kernel_rfl

private def src_splitAssignment := "var executor=null;var callCount=0;class SubPromise extends Promise{constructor(a){super(a);executor=a;callCount+/**/=1;}}var instance=Promise.try.call(SubPromise,function(){});assert.sameValue(instance.constructor,SubPromise);assert.sameValue(instance instanceof SubPromise,true);assert.sameValue(callCount,1);assert.sameValue(typeof executor,'function');"
theorem splitAssignment : verdict src_splitAssignment = "unsupported" := by kernel_rfl

private def src_callerSpecified := "var executor=null;var callCount=0;class SubPromise extends Promise{constructor(a){super(a);executor=a;callCount+=1;}}var instance=Promise.try.call(Promise,function(){});assert.sameValue(instance.constructor,SubPromise);assert.sameValue(instance instanceof SubPromise,true);assert.sameValue(callCount,1);assert.sameValue(typeof executor,'function');"
theorem callerSpecified : verdict src_callerSpecified = "unsupported" := by kernel_rfl

private def src_undeclaredTarget := "var instance=Promise.try(function(){});assert.sameValue(instance.constructor,Promise);assert.sameValue(instance instanceof SubPromise,true);"
theorem undeclaredTarget : verdict src_undeclaredTarget = "unsupported" := by kernel_rfl

private def src_appended := "assert.throws(TypeError,function(){Promise.try.call(eval);});void 0;"
theorem appended : verdict src_appended = "unsupported" := by kernel_rfl

end JsProof.Test262.PromiseTry.Tests

#print axioms JsProof.Test262.PromiseTry.Primitive
#print axioms JsProof.Test262.PromiseTry.Attempt
#print axioms JsProof.Test262.PromiseTry.ExceptionKind
#print axioms JsProof.Test262.PromiseTry.Probe
#print axioms JsProof.Test262.PromiseTry.Capture
#print axioms JsProof.Test262.PromiseTry.Inspect
#print axioms JsProof.Test262.PromiseTry.File
#print axioms JsProof.Test262.PromiseTry.Executor
#print axioms JsProof.Test262.PromiseTry.Event
#print axioms JsProof.Test262.PromiseTry.State
#print axioms JsProof.Test262.PromiseTry.State.log
#print axioms JsProof.Test262.PromiseTry.State.reserve
#print axioms JsProof.Test262.PromiseTry.Thrown
#print axioms JsProof.Test262.PromiseTry.Built
#print axioms JsProof.Test262.PromiseTry.fail
#print axioms JsProof.Test262.PromiseTry.abort
#print axioms JsProof.Test262.PromiseTry.Attempt.kind
#print axioms JsProof.Test262.PromiseTry.Attempt.start
#print axioms JsProof.Test262.PromiseTry.Attempt.objects
#print axioms JsProof.Test262.PromiseTry.Attempt.symbols
#print axioms JsProof.Test262.PromiseTry.Stopped
#print axioms JsProof.Test262.PromiseTry.abort_stops
#print axioms JsProof.Test262.PromiseTry.eval_early
#print axioms JsProof.Test262.PromiseTry.primitive_early
#print axioms JsProof.Test262.PromiseTry.custom_early
#print axioms JsProof.Test262.PromiseTry.probe
#print axioms JsProof.Test262.PromiseTry.probes
#print axioms JsProof.Test262.PromiseTry.Checked
#print axioms JsProof.Test262.PromiseTry.probe_iff
#print axioms JsProof.Test262.PromiseTry.probes_iff
#print axioms JsProof.Test262.PromiseTry.Checked.untouched
#print axioms JsProof.Test262.PromiseTry.prototypes
#print axioms JsProof.Test262.PromiseTry.inherited
#print axioms JsProof.Test262.PromiseTry.onChain
#print axioms JsProof.Test262.PromiseTry.nearest
#print axioms JsProof.Test262.PromiseTry.has_instance
#print axioms JsProof.Test262.PromiseTry.instance_iff
#print axioms JsProof.Test262.PromiseTry.inspect
#print axioms JsProof.Test262.PromiseTry.inspect_iff
#print axioms JsProof.Test262.PromiseTry.typeOf
#print axioms JsProof.Test262.PromiseTry.counter
#print axioms JsProof.Test262.PromiseTry.counter_iff
#print axioms JsProof.Test262.PromiseTry.allocated
#print axioms JsProof.Test262.PromiseTry.expose
#print axioms JsProof.Test262.PromiseTry.prepare
#print axioms JsProof.Test262.PromiseTry.prepared_world
#print axioms JsProof.Test262.PromiseTry.after
#print axioms JsProof.Test262.PromiseTry.emptyCallback
#print axioms JsProof.Test262.PromiseTry.build
#print axioms JsProof.Test262.PromiseTry.Constructed
#print axioms JsProof.Test262.PromiseTry.build_iff
#print axioms JsProof.Test262.PromiseTry.Constructed.output
#print axioms JsProof.Test262.PromiseTry.Constructed.direct
#print axioms JsProof.Test262.PromiseTry.Constructed.derived
#print axioms JsProof.Test262.PromiseTry.Constructed.immediate
#print axioms JsProof.Test262.PromiseTry.verify
#print axioms JsProof.Test262.PromiseTry.Recorded
#print axioms JsProof.Test262.PromiseTry.verify_iff
#print axioms JsProof.Test262.PromiseTry.Recorded.accepted
#print axioms JsProof.Test262.PromiseTry.Recorded.retains
#print axioms JsProof.Test262.PromiseTry.State.complete
#print axioms JsProof.Test262.PromiseTry.State.Normal
#print axioms JsProof.Test262.PromiseTry.empty
#print axioms JsProof.Test262.PromiseTry.State.normal_iff
#print axioms JsProof.Test262.PromiseTry.File.run
#print axioms JsProof.Test262.PromiseTry.File.Execution
#print axioms JsProof.Test262.PromiseTry.File.run_iff
#print axioms JsProof.Test262.PromiseTry.File.Success
#print axioms JsProof.Test262.PromiseTry.File.check
#print axioms JsProof.Test262.PromiseTry.File.check_iff
#print axioms JsProof.Test262.PromiseTry.File.Execution.unique
#print axioms JsProof.Test262.PromiseTry.Checked.expected
#print axioms JsProof.Test262.PromiseTry.Correct
#print axioms JsProof.Test262.PromiseTry.Facts
#print axioms JsProof.Test262.PromiseTry.File.Execution.facts
#print axioms JsProof.Test262.PromiseTry.File.Post
#print axioms JsProof.Test262.PromiseTry.File.Success.post
#print axioms JsProof.Test262.PromiseTry.Tokens
#print axioms JsProof.Test262.PromiseTry.Reader
#print axioms JsProof.Test262.PromiseTry.lexAll
#print axioms JsProof.Test262.PromiseTry.readKind
#print axioms JsProof.Test262.PromiseTry.readReceiver
#print axioms JsProof.Test262.PromiseTry.badCall
#print axioms JsProof.Test262.PromiseTry.badCalls
#print axioms JsProof.Test262.PromiseTry.custom
#print axioms JsProof.Test262.PromiseTry.same
#print axioms JsProof.Test262.PromiseTry.family
#print axioms JsProof.Test262.PromiseTry.inspectInstance
#print axioms JsProof.Test262.PromiseTry.readInit
#print axioms JsProof.Test262.PromiseTry.direct
#print axioms JsProof.Test262.PromiseTry.counted
#print axioms JsProof.Test262.PromiseTry.readFile
#print axioms JsProof.Test262.PromiseTry.parse
#print axioms JsProof.Test262.PromiseTry.parse_iff
#print axioms JsProof.Test262.PromiseTry.Pass
#print axioms JsProof.Test262.PromiseTry.pass
#print axioms JsProof.Test262.PromiseTry.Pass.checked
#print axioms JsProof.Test262.PromiseTry.Pass.completed
#print axioms JsProof.Test262.PromiseTry.Tests.primitives
#print axioms JsProof.Test262.PromiseTry.Tests.evalTypeError
#print axioms JsProof.Test262.PromiseTry.Tests.validCustom
#print axioms JsProof.Test262.PromiseTry.Tests.differentConstructor
#print axioms JsProof.Test262.PromiseTry.Tests.primitiveExpectedTest
#print axioms JsProof.Test262.PromiseTry.Tests.stopAtSecond
#print axioms JsProof.Test262.PromiseTry.Tests.baseIdentity
#print axioms JsProof.Test262.PromiseTry.Tests.baseInverse
#print axioms JsProof.Test262.PromiseTry.Tests.subDerived
#print axioms JsProof.Test262.PromiseTry.Tests.subInherits
#print axioms JsProof.Test262.PromiseTry.Tests.wrongConstructor
#print axioms JsProof.Test262.PromiseTry.Tests.wrongPrototype
#print axioms JsProof.Test262.PromiseTry.Tests.wrongCount
#print axioms JsProof.Test262.PromiseTry.Tests.wrongKind
#print axioms JsProof.Test262.PromiseTry.Tests.overrun
#print axioms JsProof.Test262.PromiseTry.Tests.unobserved
#print axioms JsProof.Test262.PromiseTry.Tests.missingCallback
#print axioms JsProof.Test262.PromiseTry.Tests.badCallback
#print axioms JsProof.Test262.PromiseTry.Tests.boundEval
#print axioms JsProof.Test262.PromiseTry.Tests.customNoDecl
#print axioms JsProof.Test262.PromiseTry.Tests.wrongThrow
#print axioms JsProof.Test262.PromiseTry.Tests.lineAfterThrow
#print axioms JsProof.Test262.PromiseTry.Tests.starArgument
#print axioms JsProof.Test262.PromiseTry.Tests.innerEval
#print axioms JsProof.Test262.PromiseTry.Tests.ctorMissingAssignment
#print axioms JsProof.Test262.PromiseTry.Tests.superArgument
#print axioms JsProof.Test262.PromiseTry.Tests.reordered
#print axioms JsProof.Test262.PromiseTry.Tests.splitAssignment
#print axioms JsProof.Test262.PromiseTry.Tests.callerSpecified
#print axioms JsProof.Test262.PromiseTry.Tests.undeclaredTarget
#print axioms JsProof.Test262.PromiseTry.Tests.appended
