import Test262Reflexivity
import Test262AsyncPromiseTry
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncPromiseTry.Tests

private def verdict (helpers : Bool) (src : String) : String := Id.run do
  let .ok input := lexAll src | return "unsupported"
  let some f := parse helpers input | return "unsupported"
  let some last := f.run | return "blocked"
  if f.complete last then return "passed"
  let w := last.world
  if !w.tasks.queue.isEmpty then return "unfinished"
  match w.host.reports with
  | [] => return "missing"
  | [v] =>
    if v.truth then
      if !w.tasks.unhandled.isEmpty then return "unhandledReported"
      return "failed"
    return "masked"
  | _ => return "duplicate"

private def src_returnIdentity := "var sentinel={sentinel:true};asyncTest(function(){return Promise.try(function(){return sentinel;}).then(function(v){assert.sameValue(v,sentinel);});});"
theorem returnIdentity : verdict false src_returnIdentity = "passed" := by kernel_rfl

private def src_wrongIdentity := "var sentinel={sentinel:true};asyncTest(function(){return Promise.try(function(){return sentinel;}).then(function(v){assert.sameValue(v,Test262Error);});});"
theorem wrongIdentity : verdict false src_wrongIdentity = "failed" := by kernel_rfl

private def src_numberValue := "var sentinel={sentinel:true};asyncTest(function(){return Promise.try(function(){return 42;}).then(function(v){assert.sameValue(v,42);});});"
theorem numberValue : verdict false src_numberValue = "passed" := by kernel_rfl

private def src_falseValue := "var sentinel={sentinel:true};asyncTest(function(){return Promise.try(function(){return false;}).then(function(v){assert.sameValue(v,false);});});"
theorem falseValue : verdict false src_falseValue = "passed" := by kernel_rfl

private def src_throwInstead := "var sentinel={sentinel:true};asyncTest(function(){return Promise.try(function(){throw sentinel;}).then(function(v){assert.sameValue(v,sentinel);});});"
theorem throwInstead : verdict false src_throwInstead = "failed" := by kernel_rfl

private def src_maskedZero := "var sentinel={sentinel:true};asyncTest(function(){return Promise.try(function(){throw 0;}).then(function(v){assert.sameValue(v,sentinel);});});"
theorem maskedZero : verdict false src_maskedZero = "masked" := by kernel_rfl

private def src_subclass := "class SubPromise extends Promise{constructor(executor){super(executor);}}var error={};var instance=SubPromise.try(function(){throw error;});assert(instance instanceof SubPromise);asyncTest(function(){return instance.then(function(){throw new Test262Error('unexpected');},function(observedError){assert.sameValue(observedError,error);});});"
theorem subclass : verdict false src_subclass = "passed" := by kernel_rfl

private def src_subclassBase := "class SubPromise extends Promise{constructor(executor){super(executor);}}var error={};var instance=SubPromise.try(function(){throw error;});assert(instance instanceof Promise);asyncTest(function(){return instance.then(function(){throw new Test262Error('unexpected');},function(observedError){assert.sameValue(observedError,error);});});"
theorem subclassBase : verdict false src_subclassBase = "passed" := by kernel_rfl

private def src_unexpectedReturn := "class SubPromise extends Promise{constructor(executor){super(executor);}}var error={};var instance=SubPromise.try(function(){return error;});assert(instance instanceof SubPromise);asyncTest(function(){return instance.then(function(){throw new Test262Error('unexpected');},function(observedError){assert.sameValue(observedError,error);});});"
theorem unexpectedReturn : verdict false src_unexpectedReturn = "failed" := by kernel_rfl

private def src_differentError := "class SubPromise extends Promise{constructor(executor){super(executor);}}var error={};var instance=SubPromise.try(function(){throw new Test262Error();});assert(instance instanceof SubPromise);asyncTest(function(){return instance.then(function(){throw new Test262Error('unexpected');},function(observedError){assert.sameValue(observedError,error);});});"
theorem differentError : verdict false src_differentError = "failed" := by kernel_rfl

private def src_sameFalsy := "class SubPromise extends Promise{constructor(executor){super(executor);}}var error={};var instance=SubPromise.try(function(){throw 0;});assert(instance instanceof SubPromise);asyncTest(function(){return instance.then(function(){throw new Test262Error('unexpected');},function(observedError){assert.sameValue(observedError,0);});});"
theorem sameFalsy : verdict false src_sameFalsy = "passed" := by kernel_rfl

private def src_throwsTest := "asyncTest(function(){return assert.throwsAsync(Test262Error,function(){return Promise.try(function(){throw new Test262Error();})},'wanted Test262Error');});"
theorem throwsTest : verdict false src_throwsTest = "passed" := by kernel_rfl

private def src_throwsPrimitive := "asyncTest(function(){return assert.throwsAsync(Test262Error,function(){return Promise.try(function(){throw 'Test262Error';})},'wanted Test262Error');});"
theorem throwsPrimitive : verdict false src_throwsPrimitive = "failed" := by kernel_rfl

private def src_throwsConstructor := "asyncTest(function(){return assert.throwsAsync(Test262Error,function(){return Promise.try(function(){throw Test262Error;})},'wanted Test262Error');});"
theorem throwsConstructor : verdict false src_throwsConstructor = "failed" := by kernel_rfl

private def src_returnsConstructor := "asyncTest(function(){return assert.throwsAsync(Test262Error,function(){return Promise.try(function(){return Test262Error;})},'wanted Test262Error');});"
theorem returnsConstructor : verdict false src_returnsConstructor = "failed" := by kernel_rfl

private def src_argumentsInOrder := "var sentinel={sentinel:true};asyncTest(function(){return Promise.try(function(){assert.compareArray(Array.prototype.slice.call(arguments),[1,2,Test262Error,sentinel]);},1,2,Test262Error,sentinel);});"
theorem argumentsInOrder : verdict true src_argumentsInOrder = "passed" := by kernel_rfl

private def src_emptyArguments := "var sentinel={sentinel:true};asyncTest(function(){return Promise.try(function(){assert.compareArray(Array.prototype.slice.call(arguments),[]);},);});"
theorem emptyArguments : verdict true src_emptyArguments = "passed" := by kernel_rfl

private def src_duplicateIdentities := "var sentinel={sentinel:true};asyncTest(function(){return Promise.try(function(){assert.compareArray(Array.prototype.slice.call(arguments),[sentinel,undefined,sentinel]);},sentinel,undefined,sentinel);});"
theorem duplicateIdentities : verdict true src_duplicateIdentities = "passed" := by kernel_rfl

private def src_wrongNumber := "var sentinel={sentinel:true};asyncTest(function(){return Promise.try(function(){assert.compareArray(Array.prototype.slice.call(arguments),[1,2,Test262Error,sentinel]);},1,3,Test262Error,sentinel);});"
theorem wrongNumber : verdict true src_wrongNumber = "failed" := by kernel_rfl

private def src_wrongOrder := "var sentinel={sentinel:true};asyncTest(function(){return Promise.try(function(){assert.compareArray(Array.prototype.slice.call(arguments),[1,2,Test262Error,sentinel]);},1,2,sentinel,Test262Error);});"
theorem wrongOrder : verdict true src_wrongOrder = "failed" := by kernel_rfl

private def src_missingLast := "var sentinel={sentinel:true};asyncTest(function(){return Promise.try(function(){assert.compareArray(Array.prototype.slice.call(arguments),[1,2,Test262Error,sentinel]);},1,2,Test262Error);});"
theorem missingLast : verdict true src_missingLast = "failed" := by kernel_rfl

private def src_tooLong := "var sentinel={sentinel:true};asyncTest(function(){return Promise.try(function(){assert.compareArray(Array.prototype.slice.call(arguments),[1,2,Test262Error,sentinel]);},1,2,Test262Error,sentinel,false);});"
theorem tooLong : verdict true src_tooLong = "failed" := by kernel_rfl

private def src_compareWithoutHelper := "var sentinel={sentinel:true};asyncTest(function(){return Promise.try(function(){assert.compareArray(Array.prototype.slice.call(arguments),[1,2,Test262Error,sentinel]);},1,2,Test262Error,sentinel);});"
theorem compareWithoutHelper : verdict false src_compareWithoutHelper = "unsupported" := by kernel_rfl

private def src_extraHelper := "asyncTest(function(){return assert.throwsAsync(Test262Error,function(){return Promise.try(function(){throw new Test262Error();})},'wanted Test262Error');});"
theorem extraHelper : verdict true src_extraHelper = "unsupported" := by kernel_rfl

private def src_missingBinding := "var sentinel={sentinel:true};asyncTest(function(){return Promise.try(function(){return error;}).then(function(v){assert.sameValue(v,sentinel);});});"
theorem missingBinding : verdict false src_missingBinding = "unsupported" := by kernel_rfl

private def src_wrongDecl := "class SubPromise extends Promise{constructor(executor){super(executor);}}var sentinel={};var instance=SubPromise.try(function(){throw error;});assert(instance instanceof SubPromise);asyncTest(function(){return instance.then(function(){throw new Test262Error('unexpected');},function(observedError){assert.sameValue(observedError,error);});});"
theorem wrongDecl : verdict false src_wrongDecl = "unsupported" := by kernel_rfl

private def src_forwardedNothing := "class SubPromise extends Promise{constructor(executor){super();}}var error={};var instance=SubPromise.try(function(){throw error;});assert(instance instanceof SubPromise);asyncTest(function(){return instance.then(function(){throw new Test262Error('unexpected');},function(observedError){assert.sameValue(observedError,error);});});"
theorem forwardedNothing : verdict false src_forwardedNothing = "unsupported" := by kernel_rfl

private def src_forwardedTwice := "class SubPromise extends Promise{constructor(executor){super(executor);super(executor);}}var error={};var instance=SubPromise.try(function(){throw error;});assert(instance instanceof SubPromise);asyncTest(function(){return instance.then(function(){throw new Test262Error('unexpected');},function(observedError){assert.sameValue(observedError,error);});});"
theorem forwardedTwice : verdict false src_forwardedTwice = "unsupported" := by kernel_rfl

private def src_superModified := "class SubPromise extends Object{constructor(executor){super(executor);}}var error={};var instance=SubPromise.try(function(){throw error;});assert(instance instanceof SubPromise);asyncTest(function(){return instance.then(function(){throw new Test262Error('unexpected');},function(observedError){assert.sameValue(observedError,error);});});"
theorem superModified : verdict false src_superModified = "unsupported" := by kernel_rfl

private def src_constructorCollision := "class SubPromise extends Promise{constructor(executor){super(executor);}}var error={};var instance=Promise.try(function(){throw error;});assert(instance instanceof SubPromise);asyncTest(function(){return instance.then(function(){throw new Test262Error('unexpected');},function(observedError){assert.sameValue(observedError,error);});});"
theorem constructorCollision : verdict false src_constructorCollision = "unsupported" := by kernel_rfl

private def src_badScope := "var sentinel={sentinel:true};asyncTest(function(){return Promise.try(function(sentinel){assert.compareArray(Array.prototype.slice.call(arguments),[1,2,Test262Error,sentinel]);},1,2,Test262Error,sentinel);});"
theorem badScope : verdict true src_badScope = "unsupported" := by kernel_rfl

private def src_wrongSlice := "var sentinel={sentinel:true};asyncTest(function(){return Promise.try(function(){assert.compareArray(Array.prototype.slice.call(arguments,1),[1,2,Test262Error,sentinel]);},1,2,Test262Error,sentinel);});"
theorem wrongSlice : verdict true src_wrongSlice = "unsupported" := by kernel_rfl

private def src_wrongParameter := "var sentinel={sentinel:true};asyncTest(function(){return Promise.try(function(){return sentinel;}).then(function(x){assert.sameValue(v,sentinel);});});"
theorem wrongParameter : verdict false src_wrongParameter = "unsupported" := by kernel_rfl

private def src_misdirected := "asyncTest(function(){return assert.throwsAsync(Error,function(){return Promise.try(function(){throw new Test262Error();})},'wanted Test262Error');});"
theorem misdirected : verdict false src_misdirected = "unsupported" := by kernel_rfl

private def src_earlyThrow := "asyncTest(function(){return assert.throwsAsync(Test262Error,function(){throw 1;return Promise.try(function(){throw new Test262Error();})},'wanted Test262Error');});"
theorem earlyThrow : verdict false src_earlyThrow = "unsupported" := by kernel_rfl

private def src_lineAfterThrow := "asyncTest(function(){return assert.throwsAsync(Test262Error,function(){return Promise.try(function(){throw/*\n*/new Test262Error();})},'wanted Test262Error');});"
theorem lineAfterThrow : verdict false src_lineAfterThrow = "unsupported" := by kernel_rfl

private def src_lineAfterReturn := "var sentinel={sentinel:true};asyncTest(function(){return Promise.try(function(){return\nsentinel;}).then(function(v){assert.sameValue(v,sentinel);});});"
theorem lineAfterReturn : verdict false src_lineAfterReturn = "unsupported" := by kernel_rfl

private def src_missingHelperCall := "var sentinel={sentinel:true};run(function(){return Promise.try(function(){return sentinel;}).then(function(v){assert.sameValue(v,sentinel);});});"
theorem missingHelperCall : verdict false src_missingHelperCall = "unsupported" := by kernel_rfl

private def src_extraStatement := "asyncTest(function(){return assert.throwsAsync(Test262Error,function(){return Promise.try(function(){throw new Test262Error();})},'wanted Test262Error');});$DONE()"
theorem extraStatement : verdict false src_extraStatement = "unsupported" := by kernel_rfl

end JsProof.Test262.AsyncPromiseTry.Tests

#print axioms JsProof.Test262.AsyncPromiseTry.Family
#print axioms JsProof.Test262.AsyncPromiseTry.Family.instanceOf
#print axioms JsProof.Test262.AsyncPromiseTry.Family.instance_iff
#print axioms JsProof.Test262.AsyncPromiseTry.Family.derived
#print axioms JsProof.Test262.AsyncPromiseTry.sentinel
#print axioms JsProof.Test262.AsyncPromiseTry.errorRef
#print axioms JsProof.Test262.AsyncPromiseTry.testConstructor
#print axioms JsProof.Test262.AsyncPromiseTry.initial
#print axioms JsProof.Test262.AsyncPromiseTry.Body
#print axioms JsProof.Test262.AsyncPromiseTry.Client
#print axioms JsProof.Test262.AsyncPromiseTry.File
#print axioms JsProof.Test262.AsyncPromiseTry.File.helper
#print axioms JsProof.Test262.AsyncPromiseTry.Invocation
#print axioms JsProof.Test262.AsyncPromiseTry.Context
#print axioms JsProof.Test262.AsyncPromiseTry.Snapshot
#print axioms JsProof.Test262.AsyncPromiseTry.index
#print axioms JsProof.Test262.AsyncPromiseTry.slice
#print axioms JsProof.Test262.AsyncPromiseTry.slice_arguments
#print axioms JsProof.Test262.AsyncPromiseTry.compare
#print axioms JsProof.Test262.AsyncPromiseTry.compare_iff
#print axioms JsProof.Test262.AsyncPromiseTry.checkArgs
#print axioms JsProof.Test262.AsyncPromiseTry.checkArgs_iff
#print axioms JsProof.Test262.AsyncPromiseTry.test
#print axioms JsProof.Test262.AsyncPromiseTry.callback
#print axioms JsProof.Test262.AsyncPromiseTry.call
#print axioms JsProof.Test262.AsyncPromiseTry.invoke
#print axioms JsProof.Test262.AsyncPromiseTry.Performed
#print axioms JsProof.Test262.AsyncPromiseTry.invoke_iff
#print axioms JsProof.Test262.AsyncPromiseTry.test_segment
#print axioms JsProof.Test262.AsyncPromiseTry.callback_segment
#print axioms JsProof.Test262.AsyncPromiseTry.call_segment
#print axioms JsProof.Test262.AsyncPromiseTry.Performed.segment
#print axioms JsProof.Test262.AsyncPromiseTry.Performed.once
#print axioms JsProof.Test262.AsyncPromiseTry.throw_input
#print axioms JsProof.Test262.AsyncPromiseTry.args_success
#print axioms JsProof.Test262.AsyncPromiseTry.callback_data
#print axioms JsProof.Test262.AsyncPromiseTry.clean_read
#print axioms JsProof.Test262.AsyncPromiseTry.clean_settled
#print axioms JsProof.Test262.AsyncPromiseTry.Performed.immediate
#print axioms JsProof.Test262.AsyncPromiseTry.isTestError
#print axioms JsProof.Test262.AsyncPromiseTry.isTestError_iff
#print axioms JsProof.Test262.AsyncPromiseTry.matchResult
#print axioms JsProof.Test262.AsyncPromiseTry.Matches
#print axioms JsProof.Test262.AsyncPromiseTry.matchResult_iff
#print axioms JsProof.Test262.AsyncPromiseTry.check
#print axioms JsProof.Test262.AsyncPromiseTry.check_segment
#print axioms JsProof.Test262.AsyncPromiseTry.hostArgument
#print axioms JsProof.Test262.AsyncPromiseTry.report
#print axioms JsProof.Test262.AsyncPromiseTry.report_segment
#print axioms JsProof.Test262.AsyncPromiseTry.normal_report
#print axioms JsProof.Test262.AsyncPromiseTry.abrupt_report
#print axioms JsProof.Test262.AsyncPromiseTry.File.before
#print axioms JsProof.Test262.AsyncPromiseTry.File.before_segment
#print axioms JsProof.Test262.AsyncPromiseTry.attach
#print axioms JsProof.Test262.AsyncPromiseTry.attach_segment
#print axioms JsProof.Test262.AsyncPromiseTry.relay
#print axioms JsProof.Test262.AsyncPromiseTry.relay_segment
#print axioms JsProof.Test262.AsyncPromiseTry.Subscription
#print axioms JsProof.Test262.AsyncPromiseTry.subscribe
#print axioms JsProof.Test262.AsyncPromiseTry.throws_setup
#print axioms JsProof.Test262.AsyncPromiseTry.subscribe_segment
#print axioms JsProof.Test262.AsyncPromiseTry.File.launch
#print axioms JsProof.Test262.AsyncPromiseTry.Started
#print axioms JsProof.Test262.AsyncPromiseTry.launch_ok
#print axioms JsProof.Test262.AsyncPromiseTry.Role
#print axioms JsProof.Test262.AsyncPromiseTry.role
#print axioms JsProof.Test262.AsyncPromiseTry.consume
#print axioms JsProof.Test262.AsyncPromiseTry.notify
#print axioms JsProof.Test262.AsyncPromiseTry.react
#print axioms JsProof.Test262.AsyncPromiseTry.handle
#print axioms JsProof.Test262.AsyncPromiseTry.engine
#print axioms JsProof.Test262.AsyncPromiseTry.consume_segment
#print axioms JsProof.Test262.AsyncPromiseTry.notify_segment
#print axioms JsProof.Test262.AsyncPromiseTry.react_segment
#print axioms JsProof.Test262.AsyncPromiseTry.handle_segment
#print axioms JsProof.Test262.AsyncPromiseTry.event
#print axioms JsProof.Test262.AsyncPromiseTry.expected
#print axioms JsProof.Test262.AsyncPromiseTry.tape
#print axioms JsProof.Test262.AsyncPromiseTry.tape_idle
#print axioms JsProof.Test262.AsyncPromiseTry.tape_iff
#print axioms JsProof.Test262.AsyncPromiseTry.job_effects
#print axioms JsProof.Test262.AsyncPromiseTry.job_promises
#print axioms JsProof.Test262.AsyncPromiseTry.settled
#print axioms JsProof.Test262.AsyncPromiseTry.fifo
#print axioms JsProof.Test262.AsyncPromiseTry.Final
#print axioms JsProof.Test262.AsyncPromiseTry.File.run
#print axioms JsProof.Test262.AsyncPromiseTry.File.Execution
#print axioms JsProof.Test262.AsyncPromiseTry.File.run_iff
#print axioms JsProof.Test262.AsyncPromiseTry.File.Execution.unique
#print axioms JsProof.Test262.AsyncPromiseTry.File.Execution.effects
#print axioms JsProof.Test262.AsyncPromiseTry.File.Execution.atMostOnce
#print axioms JsProof.Test262.AsyncPromiseTry.File.Execution.synchronous
#print axioms JsProof.Test262.AsyncPromiseTry.resultAt
#print axioms JsProof.Test262.AsyncPromiseTry.resultAt_iff
#print axioms JsProof.Test262.AsyncPromiseTry.settledSlots
#print axioms JsProof.Test262.AsyncPromiseTry.all_settled
#print axioms JsProof.Test262.AsyncPromiseTry.File.complete
#print axioms JsProof.Test262.AsyncPromiseTry.File.Success
#print axioms JsProof.Test262.AsyncPromiseTry.File.check
#print axioms JsProof.Test262.AsyncPromiseTry.File.check_iff
#print axioms JsProof.Test262.AsyncPromiseTry.File.Post
#print axioms JsProof.Test262.AsyncPromiseTry.File.Success.post
#print axioms JsProof.Test262.AsyncPromiseTry.File.Success.budget
#print axioms JsProof.Test262.AsyncPromiseTry.File.Success.args
#print axioms JsProof.Test262.AsyncPromiseTry.Tokens
#print axioms JsProof.Test262.AsyncPromiseTry.Reader
#print axioms JsProof.Test262.AsyncPromiseTry.lexAll
#print axioms JsProof.Test262.AsyncPromiseTry.Bound
#print axioms JsProof.Test262.AsyncPromiseTry.value
#print axioms JsProof.Test262.AsyncPromiseTry.items
#print axioms JsProof.Test262.AsyncPromiseTry.afterReturn
#print axioms JsProof.Test262.AsyncPromiseTry.afterThrow
#print axioms JsProof.Test262.AsyncPromiseTry.endBody
#print axioms JsProof.Test262.AsyncPromiseTry.asyncBlock
#print axioms JsProof.Test262.AsyncPromiseTry.endBlock
#print axioms JsProof.Test262.AsyncPromiseTry.openTry
#print axioms JsProof.Test262.AsyncPromiseTry.readExit
#print axioms JsProof.Test262.AsyncPromiseTry.readSame
#print axioms JsProof.Test262.AsyncPromiseTry.subclass
#print axioms JsProof.Test262.AsyncPromiseTry.owner
#print axioms JsProof.Test262.AsyncPromiseTry.readArguments
#print axioms JsProof.Test262.AsyncPromiseTry.readReturn
#print axioms JsProof.Test262.AsyncPromiseTry.readCaught
#print axioms JsProof.Test262.AsyncPromiseTry.readThrows
#print axioms JsProof.Test262.AsyncPromiseTry.readFile
#print axioms JsProof.Test262.AsyncPromiseTry.parse
#print axioms JsProof.Test262.AsyncPromiseTry.parse_iff
#print axioms JsProof.Test262.AsyncPromiseTry.argumentProgram
#print axioms JsProof.Test262.AsyncPromiseTry.argumentProgram_iff
#print axioms JsProof.Test262.AsyncPromiseTry.throwProgram
#print axioms JsProof.Test262.AsyncPromiseTry.throwProgram_checked
#print axioms JsProof.Test262.AsyncPromiseTry.throwProgram_history
#print axioms JsProof.Test262.AsyncPromiseTry.Pass
#print axioms JsProof.Test262.AsyncPromiseTry.pass
#print axioms JsProof.Test262.AsyncPromiseTry.Pass.checked
#print axioms JsProof.Test262.AsyncPromiseTry.Pass.completed
#print axioms JsProof.Test262.AsyncPromiseTry.Tests.returnIdentity
#print axioms JsProof.Test262.AsyncPromiseTry.Tests.wrongIdentity
#print axioms JsProof.Test262.AsyncPromiseTry.Tests.numberValue
#print axioms JsProof.Test262.AsyncPromiseTry.Tests.falseValue
#print axioms JsProof.Test262.AsyncPromiseTry.Tests.throwInstead
#print axioms JsProof.Test262.AsyncPromiseTry.Tests.maskedZero
#print axioms JsProof.Test262.AsyncPromiseTry.Tests.subclass
#print axioms JsProof.Test262.AsyncPromiseTry.Tests.subclassBase
#print axioms JsProof.Test262.AsyncPromiseTry.Tests.unexpectedReturn
#print axioms JsProof.Test262.AsyncPromiseTry.Tests.differentError
#print axioms JsProof.Test262.AsyncPromiseTry.Tests.sameFalsy
#print axioms JsProof.Test262.AsyncPromiseTry.Tests.throwsTest
#print axioms JsProof.Test262.AsyncPromiseTry.Tests.throwsPrimitive
#print axioms JsProof.Test262.AsyncPromiseTry.Tests.throwsConstructor
#print axioms JsProof.Test262.AsyncPromiseTry.Tests.returnsConstructor
#print axioms JsProof.Test262.AsyncPromiseTry.Tests.argumentsInOrder
#print axioms JsProof.Test262.AsyncPromiseTry.Tests.emptyArguments
#print axioms JsProof.Test262.AsyncPromiseTry.Tests.duplicateIdentities
#print axioms JsProof.Test262.AsyncPromiseTry.Tests.wrongNumber
#print axioms JsProof.Test262.AsyncPromiseTry.Tests.wrongOrder
#print axioms JsProof.Test262.AsyncPromiseTry.Tests.missingLast
#print axioms JsProof.Test262.AsyncPromiseTry.Tests.tooLong
#print axioms JsProof.Test262.AsyncPromiseTry.Tests.compareWithoutHelper
#print axioms JsProof.Test262.AsyncPromiseTry.Tests.extraHelper
#print axioms JsProof.Test262.AsyncPromiseTry.Tests.missingBinding
#print axioms JsProof.Test262.AsyncPromiseTry.Tests.wrongDecl
#print axioms JsProof.Test262.AsyncPromiseTry.Tests.forwardedNothing
#print axioms JsProof.Test262.AsyncPromiseTry.Tests.forwardedTwice
#print axioms JsProof.Test262.AsyncPromiseTry.Tests.superModified
#print axioms JsProof.Test262.AsyncPromiseTry.Tests.constructorCollision
#print axioms JsProof.Test262.AsyncPromiseTry.Tests.badScope
#print axioms JsProof.Test262.AsyncPromiseTry.Tests.wrongSlice
#print axioms JsProof.Test262.AsyncPromiseTry.Tests.wrongParameter
#print axioms JsProof.Test262.AsyncPromiseTry.Tests.misdirected
#print axioms JsProof.Test262.AsyncPromiseTry.Tests.earlyThrow
#print axioms JsProof.Test262.AsyncPromiseTry.Tests.lineAfterThrow
#print axioms JsProof.Test262.AsyncPromiseTry.Tests.lineAfterReturn
#print axioms JsProof.Test262.AsyncPromiseTry.Tests.missingHelperCall
#print axioms JsProof.Test262.AsyncPromiseTry.Tests.extraStatement
