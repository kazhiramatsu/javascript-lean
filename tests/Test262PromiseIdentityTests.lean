import Test262Reflexivity
import Test262PromiseIdentity
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.PromiseIdentity.Tests

private def verdict (src : String) : String := Id.run do
  let .ok input := lexAll src | return "unsupported"
  let some f := parse input | return "unsupported"
  if f.check && f.diagnostic then return "conflict"
  if f.check then return "passed"
  if f.diagnostic then return "unhandled"
  return "failed"

private def src_sameNative := "var promise1=new Promise(function(){});var promise2;promise1.constructor=Promise;promise2=Promise.resolve(promise1);assert.sameValue(promise1===promise2,true);"
theorem sameNative : verdict src_sameNative = "passed" := by kernel_rfl

private def src_defaultSpecies := "var promise1=new Promise(function(){});var promise2;promise1.constructor=undefined;promise2=Promise.resolve(promise1);assert.sameValue(promise1===promise2,false);"
theorem defaultSpecies : verdict src_defaultSpecies = "passed" := by kernel_rfl

private def src_nullOwner := "var promise1=new Promise(function(){});var promise2;promise1.constructor=null;promise2=Promise.resolve(promise1);assert.sameValue(promise1===promise2,false);"
theorem nullOwner : verdict src_nullOwner = "unhandled" := by kernel_rfl

private def src_zeroOwner := "var promise1=new Promise(function(){});var promise2;promise1.constructor=0;promise2=Promise.resolve(promise1);assert.sameValue(promise1===promise2,false);"
theorem zeroOwner : verdict src_zeroOwner = "unhandled" := by kernel_rfl

private def src_stringOwner := "var promise1=new Promise(function(){});var promise2;promise1.constructor='x';promise2=Promise.resolve(promise1);assert.sameValue(promise1===promise2,false);"
theorem stringOwner : verdict src_stringOwner = "unhandled" := by kernel_rfl

private def src_booleanOwner := "var promise1=new Promise(function(){});var promise2;promise1.constructor=true;promise2=Promise.resolve(promise1);assert.sameValue(promise1===promise2,false);"
theorem booleanOwner : verdict src_booleanOwner = "unhandled" := by kernel_rfl

private def src_wrongIdentity := "var promise1=new Promise(function(){});var promise2;promise1.constructor=Promise;promise2=Promise.resolve(promise1);assert.sameValue(promise1===promise2,false);"
theorem wrongIdentity : verdict src_wrongIdentity = "failed" := by kernel_rfl

private def src_wrongDefault := "var promise1=new Promise(function(){});var promise2;promise1.constructor=undefined;promise2=Promise.resolve(promise1);assert.sameValue(promise1===promise2,true);"
theorem wrongDefault : verdict src_wrongDefault = "failed" := by kernel_rfl

private def src_failedBeforeRejection := "var promise1=new Promise(function(){});var promise2;promise1.constructor=null;promise2=Promise.resolve(promise1);assert.sameValue(promise1===promise2,true);"
theorem failedBeforeRejection : verdict src_failedBeforeRejection = "failed" := by kernel_rfl

private def src_undefinedThis := "var promise=new Promise(function(){});promise.constructor=undefined;assert.throws(TypeError,function(){Promise.resolve.call(undefined,promise);});"
theorem undefinedThis : verdict src_undefinedThis = "passed" := by kernel_rfl

private def src_nullThis := "var promise=new Promise(function(){});promise.constructor=null;assert.throws(TypeError,function(){Promise.resolve.call(null,promise);});"
theorem nullThis : verdict src_nullThis = "passed" := by kernel_rfl

private def src_mixed := "var promise=new Promise(function(){});promise.constructor=1;assert.throws(TypeError,function(){Promise.resolve.call(false,promise);});promise.constructor='x';assert.throws(TypeError,function(){Promise.resolve.call(true,promise);});promise.constructor=null;assert.throws(TypeError,function(){Promise.resolve.call(undefined,promise);});"
theorem mixed : verdict src_mixed = "passed" := by kernel_rfl

private def src_symbol := "var promise=new Promise(function(){});var symbol=Symbol();promise.constructor=symbol;assert.throws(TypeError,function(){Promise.resolve.call(symbol,promise);});"
theorem symbol : verdict src_symbol = "passed" := by kernel_rfl

private def src_symbolTwice := "var promise=new Promise(function(){});var symbol=Symbol();promise.constructor=symbol;assert.throws(TypeError,function(){Promise.resolve.call(symbol,promise);});promise.constructor=symbol;assert.throws(TypeError,function(){Promise.resolve.call(symbol,promise);});"
theorem symbolTwice : verdict src_symbolTwice = "passed" := by kernel_rfl

private def src_symbolMismatch := "var promise=new Promise(function(){});var symbol=Symbol();promise.constructor=symbol;assert.throws(TypeError,function(){Promise.resolve.call(null,promise);});"
theorem symbolMismatch : verdict src_symbolMismatch = "passed" := by kernel_rfl

private def src_override := "var value={};var rejectCallCount=0;var thenable=new Promise(function(resolve){resolve();});var resolvedValue;thenable.then=function(resolve){resolve(value);};Promise.resolve(thenable).then(function(val){resolvedValue=val;},function(){rejectCallCount+=1;});assert.sameValue(resolvedValue,value);assert.sameValue(rejectCallCount,0);"
theorem override : verdict src_override = "passed" := by kernel_rfl

private def src_skipped := "var value={};var rejectCallCount=0;var thenable=new Promise(function(resolve){resolve();});var resolvedValue;thenable.then=function(resolve,reject){};Promise.resolve(thenable).then(function(val){resolvedValue=val;},function(){rejectCallCount+=1;});assert.sameValue(resolvedValue,undefined);assert.sameValue(rejectCallCount,0);"
theorem skipped : verdict src_skipped = "passed" := by kernel_rfl

private def src_ownReject := "var value={};var rejectCallCount=0;var thenable=new Promise(function(resolve){resolve();});var resolvedValue;thenable.then=function(resolve,reject){reject();};Promise.resolve(thenable).then(function(val){resolvedValue=val;},function(){rejectCallCount+=1;});assert.sameValue(resolvedValue,undefined);assert.sameValue(rejectCallCount,1);"
theorem ownReject : verdict src_ownReject = "passed" := by kernel_rfl

private def src_repeated := "var value={};var rejectCallCount=0;var thenable=new Promise(function(resolve){resolve();});var resolvedValue;thenable.then=function(resolve,reject){resolve(value);reject();resolve(value);reject();};Promise.resolve(thenable).then(function(val){resolvedValue=val;},function(){rejectCallCount+=1;});assert.sameValue(resolvedValue,value);assert.sameValue(rejectCallCount,2);"
theorem repeated : verdict src_repeated = "passed" := by kernel_rfl

private def src_cleared := "var value={};var rejectCallCount=0;var thenable=new Promise(function(resolve){resolve();});var resolvedValue;thenable.then=function(resolve,reject){resolve(value);reject();resolve();};Promise.resolve(thenable).then(function(val){resolvedValue=val;},function(){rejectCallCount+=1;});assert.sameValue(resolvedValue,undefined);assert.sameValue(rejectCallCount,1);"
theorem cleared : verdict src_cleared = "passed" := by kernel_rfl

private def src_overwrite := "var value={};var rejectCallCount=0;var thenable=new Promise(function(resolve){resolve();});var resolvedValue;thenable.then=function(resolve,reject){resolve();resolve(value);};Promise.resolve(thenable).then(function(val){resolvedValue=val;},function(){rejectCallCount+=1;});assert.sameValue(resolvedValue,value);assert.sameValue(rejectCallCount,0);"
theorem overwrite : verdict src_overwrite = "passed" := by kernel_rfl

private def src_bound := "var value={};var rejectCallCount=0;var thenable=new Promise(function(resolve){resolve();});var resolvedValue;thenable.then=function(resolve,reject){reject();reject();reject();reject();reject();reject();reject();reject();reject();reject();reject();reject();reject();reject();reject();reject();};Promise.resolve(thenable).then(function(val){resolvedValue=val;},function(){rejectCallCount+=1;});assert.sameValue(resolvedValue,undefined);assert.sameValue(rejectCallCount,16);"
theorem bound : verdict src_bound = "passed" := by kernel_rfl

private def src_wrongSaved := "var value={};var rejectCallCount=0;var thenable=new Promise(function(resolve){resolve();});var resolvedValue;thenable.then=function(resolve,reject){resolve(value);};Promise.resolve(thenable).then(function(val){resolvedValue=val;},function(){rejectCallCount+=1;});assert.sameValue(resolvedValue,undefined);"
theorem wrongSaved : verdict src_wrongSaved = "failed" := by kernel_rfl

private def src_wrongRejected := "var value={};var rejectCallCount=0;var thenable=new Promise(function(resolve){resolve();});var resolvedValue;thenable.then=function(resolve,reject){reject();};Promise.resolve(thenable).then(function(val){resolvedValue=val;},function(){rejectCallCount+=1;});assert.sameValue(rejectCallCount,0);"
theorem wrongRejected : verdict src_wrongRejected = "failed" := by kernel_rfl

private def src_expectedCall := "var value={};var rejectCallCount=0;var thenable=new Promise(function(resolve){resolve();});var resolvedValue;thenable.then=function(resolve,reject){};Promise.resolve(thenable).then(function(val){resolvedValue=val;},function(){rejectCallCount+=1;});assert.sameValue(resolvedValue,value);"
theorem expectedCall : verdict src_expectedCall = "failed" := by kernel_rfl

private def src_empty := "var promise=new Promise(function(){});"
theorem empty : verdict src_empty = "unsupported" := by kernel_rfl

private def src_unbound := "var promise=new Promise(function(){});promise.constructor=symbol;assert.throws(TypeError,function(){Promise.resolve.call(symbol,promise);});"
theorem unbound : verdict src_unbound = "unsupported" := by kernel_rfl

private def src_secondSymbol := "var promise=new Promise(function(){});var symbol=Symbol();promise.constructor=symbol;assert.throws(TypeError,function(){Promise.resolve.call(symbol,promise);});var symbol=Symbol();promise.constructor=symbol;assert.throws(TypeError,function(){Promise.resolve.call(symbol,promise);});"
theorem secondSymbol : verdict src_secondSymbol = "unsupported" := by kernel_rfl

private def src_wrongSubject := "var promise=new Promise(function(){});promise.constructor=null;assert.throws(TypeError,function(){Promise.resolve.call(null,other);});"
theorem wrongSubject : verdict src_wrongSubject = "unsupported" := by kernel_rfl

private def src_wrongError := "var promise=new Promise(function(){});promise.constructor=1;assert.throws(ReferenceError,function(){Promise.resolve.call(1,promise);});"
theorem wrongError : verdict src_wrongError = "unsupported" := by kernel_rfl

private def src_explicitContext := "var promise=new Promise(function(){});promise.constructor=1;assert.throws(TypeError,function(){Promise.resolve.call(Promise,promise);});"
theorem explicitContext : verdict src_explicitContext = "unsupported" := by kernel_rfl

private def src_shadowed := "var Promise=Object;var promise1=new Promise(function(){});var promise2;promise1.constructor=null;promise2=Promise.resolve(promise1);assert.sameValue(promise1===promise2,false);"
theorem shadowed : verdict src_shadowed = "unsupported" := by kernel_rfl

private def src_wrongCtor := "var promise1=new Promise(function(){});var promise2;promise1.other=null;promise2=Promise.resolve(promise1);assert.sameValue(promise1===promise2,false);"
theorem wrongCtor : verdict src_wrongCtor = "unsupported" := by kernel_rfl

private def src_getter := "var promise1=new Promise(function(){});var promise2;Object.defineProperty(promise1,'constructor',{get(){return null;}});promise2=Promise.resolve(promise1);assert.sameValue(promise1===promise2,false);"
theorem getter : verdict src_getter = "unsupported" := by kernel_rfl

private def src_noComparison := "var promise1=new Promise(function(){});var promise2;promise1.constructor=null;promise2=Promise.resolve(promise1);assert.sameValue(promise1==promise2,false);"
theorem noComparison : verdict src_noComparison = "unsupported" := by kernel_rfl

private def src_badHandler := "var value={};var rejectCallCount=0;var thenable=new Promise(function(resolve){resolve();});var resolvedValue;thenable.then=function(resolve){reject();};Promise.resolve(thenable).then(function(val){resolvedValue=val;},function(){rejectCallCount+=1;});assert.sameValue(rejectCallCount,1);"
theorem badHandler : verdict src_badHandler = "unsupported" := by kernel_rfl

private def src_excess := "var value={};var rejectCallCount=0;var thenable=new Promise(function(resolve){resolve();});var resolvedValue;thenable.then=function(resolve,reject){reject();reject();reject();reject();reject();reject();reject();reject();reject();reject();reject();reject();reject();reject();reject();reject();reject();};Promise.resolve(thenable).then(function(val){resolvedValue=val;},function(){rejectCallCount+=1;});assert.sameValue(rejectCallCount,17);"
theorem excess : verdict src_excess = "unsupported" := by kernel_rfl

private def src_unboundValue := "var value={};var rejectCallCount=0;var thenable=new Promise(function(resolve){resolve();});var resolvedValue;thenable.then=function(resolve,reject){resolve(bad);};Promise.resolve(thenable).then(function(val){resolvedValue=val;},function(){rejectCallCount+=1;});assert.sameValue(resolvedValue,value);"
theorem unboundValue : verdict src_unboundValue = "unsupported" := by kernel_rfl

private def src_wrongClaim := "var value={};var rejectCallCount=0;var thenable=new Promise(function(resolve){resolve();});var resolvedValue;thenable.then=function(resolve,reject){resolve(value);};Promise.resolve(thenable).then(function(val){resolvedValue=val;},function(){rejectCallCount+=1;});assert.sameValue(resolvedValue,other);"
theorem wrongClaim : verdict src_wrongClaim = "unsupported" := by kernel_rfl

private def src_extraStatement := "var value={};var rejectCallCount=0;var thenable=new Promise(function(resolve){resolve();});var resolvedValue;thenable.then=function(resolve,reject){resolve(value);};Promise.resolve(thenable).then(function(val){resolvedValue=val;},function(){rejectCallCount+=1;});assert.sameValue(resolvedValue,value);throw 1;"
theorem extraStatement : verdict src_extraStatement = "unsupported" := by kernel_rfl

private def src_closureCapture := "var value={};var rejectCallCount=0;var thenable=new Promise(function(resolve){resolve();});var resolvedValue;thenable.then=function(resolve,reject){resolve(value);};Promise.resolve(thenable).then(function(value){resolvedValue=val;},function(){rejectCallCount+=1;});assert.sameValue(resolvedValue,value);"
theorem closureCapture : verdict src_closureCapture = "unsupported" := by kernel_rfl

private def src_unresolved := "var value={};var rejectCallCount=0;var thenable=new Promise(function(resolve){});var resolvedValue;thenable.then=function(resolve,reject){resolve(value);};Promise.resolve(thenable).then(function(val){resolvedValue=val;},function(){rejectCallCount+=1;});assert.sameValue(resolvedValue,value);"
theorem unresolved : verdict src_unresolved = "unsupported" := by kernel_rfl

private def src_extraArgument := "var value={};var rejectCallCount=0;var thenable=new Promise(function(resolve){resolve();});var resolvedValue;thenable.then=function(resolve,reject){resolve(value,0);};Promise.resolve(thenable).then(function(val){resolvedValue=val;},function(){rejectCallCount+=1;});assert.sameValue(resolvedValue,value);"
theorem extraArgument : verdict src_extraArgument = "unsupported" := by kernel_rfl

private def src_extraThen := "var value={};var rejectCallCount=0;var thenable=new Promise(function(resolve){resolve();});var resolvedValue;thenable.then=function(resolve,reject){resolve(value);};Promise.resolve(thenable).then(function(val){resolvedValue=val;},function(){rejectCallCount+=1;});assert.sameValue(resolvedValue,value);thenable.then();"
theorem extraThen : verdict src_extraThen = "unsupported" := by kernel_rfl

end JsProof.Test262.PromiseIdentity.Tests

#print axioms JsProof.Test262.PromiseIdentity.Tokens
#print axioms JsProof.Test262.PromiseIdentity.Reader
#print axioms JsProof.Test262.PromiseIdentity.lexAll
#print axioms JsProof.Test262.PromiseIdentity.Primitive
#print axioms JsProof.Test262.PromiseIdentity.Primitive.value
#print axioms JsProof.Test262.PromiseIdentity.Trial
#print axioms JsProof.Test262.PromiseIdentity.Channel
#print axioms JsProof.Test262.PromiseIdentity.Claim
#print axioms JsProof.Test262.PromiseIdentity.Owner
#print axioms JsProof.Test262.PromiseIdentity.Owner.value
#print axioms JsProof.Test262.PromiseIdentity.File
#print axioms JsProof.Test262.PromiseIdentity.Job
#print axioms JsProof.Test262.PromiseIdentity.Started
#print axioms JsProof.Test262.PromiseIdentity.source
#print axioms JsProof.Test262.PromiseIdentity.owner
#print axioms JsProof.Test262.PromiseIdentity.base
#print axioms JsProof.Test262.PromiseIdentity.initial
#print axioms JsProof.Test262.PromiseIdentity.replace
#print axioms JsProof.Test262.PromiseIdentity.setField
#print axioms JsProof.Test262.PromiseIdentity.write_ctor
#print axioms JsProof.Test262.PromiseIdentity.write_then
#print axioms JsProof.Test262.PromiseIdentity.overwrite
#print axioms JsProof.Test262.PromiseIdentity.update
#print axioms JsProof.Test262.PromiseIdentity.allocate
#print axioms JsProof.Test262.PromiseIdentity.defer
#print axioms JsProof.Test262.PromiseIdentity.resolve
#print axioms JsProof.Test262.PromiseIdentity.primitive_first
#print axioms JsProof.Test262.PromiseIdentity.returned
#print axioms JsProof.Test262.PromiseIdentity.unchanged
#print axioms JsProof.Test262.PromiseIdentity.current
#print axioms JsProof.Test262.PromiseIdentity.latest
#print axioms JsProof.Test262.PromiseIdentity.trial
#print axioms JsProof.Test262.PromiseIdentity.contexts
#print axioms JsProof.Test262.PromiseIdentity.one
#print axioms JsProof.Test262.PromiseIdentity.all_contexts
#print axioms JsProof.Test262.PromiseIdentity.latest_nonempty
#print axioms JsProof.Test262.PromiseIdentity.final_context
#print axioms JsProof.Test262.PromiseIdentity.Local
#print axioms JsProof.Test262.PromiseIdentity.value
#print axioms JsProof.Test262.PromiseIdentity.Local.act
#print axioms JsProof.Test262.PromiseIdentity.Channel.event
#print axioms JsProof.Test262.PromiseIdentity.custom
#print axioms JsProof.Test262.PromiseIdentity.count
#print axioms JsProof.Test262.PromiseIdentity.lastValue
#print axioms JsProof.Test262.PromiseIdentity.custom_exact
#print axioms JsProof.Test262.PromiseIdentity.called
#print axioms JsProof.Test262.PromiseIdentity.beforeCall
#print axioms JsProof.Test262.PromiseIdentity.direct_call
#print axioms JsProof.Test262.PromiseIdentity.direct_order
#print axioms JsProof.Test262.PromiseIdentity.Claim.holds
#print axioms JsProof.Test262.PromiseIdentity.launch
#print axioms JsProof.Test262.PromiseIdentity.readState
#print axioms JsProof.Test262.PromiseIdentity.schedule
#print axioms JsProof.Test262.PromiseIdentity.native_start
#print axioms JsProof.Test262.PromiseIdentity.stored_start
#print axioms JsProof.Test262.PromiseIdentity.scheduled
#print axioms JsProof.Test262.PromiseIdentity.End
#print axioms JsProof.Test262.PromiseIdentity.invoke
#print axioms JsProof.Test262.PromiseIdentity.reject
#print axioms JsProof.Test262.PromiseIdentity.link
#print axioms JsProof.Test262.PromiseIdentity.forward
#print axioms JsProof.Test262.PromiseIdentity.deliver
#print axioms JsProof.Test262.PromiseIdentity.drain
#print axioms JsProof.Test262.PromiseIdentity.checkpoint
#print axioms JsProof.Test262.PromiseIdentity.rejected
#print axioms JsProof.Test262.PromiseIdentity.forwarded
#print axioms JsProof.Test262.PromiseIdentity.fallback
#print axioms JsProof.Test262.PromiseIdentity.invalid
#print axioms JsProof.Test262.PromiseIdentity.later
#print axioms JsProof.Test262.PromiseIdentity.failed_job
#print axioms JsProof.Test262.PromiseIdentity.linked_job
#print axioms JsProof.Test262.PromiseIdentity.matchesIdentity
#print axioms JsProof.Test262.PromiseIdentity.Observation
#print axioms JsProof.Test262.PromiseIdentity.Observation.heap
#print axioms JsProof.Test262.PromiseIdentity.claims
#print axioms JsProof.Test262.PromiseIdentity.guarded
#print axioms JsProof.Test262.PromiseIdentity.File.run
#print axioms JsProof.Test262.PromiseIdentity.finalState
#print axioms JsProof.Test262.PromiseIdentity.File.predicted
#print axioms JsProof.Test262.PromiseIdentity.File.asserted
#print axioms JsProof.Test262.PromiseIdentity.File.lateError
#print axioms JsProof.Test262.PromiseIdentity.final_state
#print axioms JsProof.Test262.PromiseIdentity.File.exact_run
#print axioms JsProof.Test262.PromiseIdentity.File.check
#print axioms JsProof.Test262.PromiseIdentity.File.diagnostic
#print axioms JsProof.Test262.PromiseIdentity.File.Execution
#print axioms JsProof.Test262.PromiseIdentity.File.run_iff
#print axioms JsProof.Test262.PromiseIdentity.File.Execution.unique
#print axioms JsProof.Test262.PromiseIdentity.File.host
#print axioms JsProof.Test262.PromiseIdentity.File.gates
#print axioms JsProof.Test262.PromiseIdentity.File.Success
#print axioms JsProof.Test262.PromiseIdentity.File.check_iff
#print axioms JsProof.Test262.PromiseIdentity.File.late
#print axioms JsProof.Test262.PromiseIdentity.File.diagnostic_reason
#print axioms JsProof.Test262.PromiseIdentity.Read.start
#print axioms JsProof.Test262.PromiseIdentity.Read.datum
#print axioms JsProof.Test262.PromiseIdentity.Read.primitive
#print axioms JsProof.Test262.PromiseIdentity.Read.trial
#print axioms JsProof.Test262.PromiseIdentity.Read.trials
#print axioms JsProof.Test262.PromiseIdentity.Read.contexts
#print axioms JsProof.Test262.PromiseIdentity.Read.replacement
#print axioms JsProof.Test262.PromiseIdentity.Read.bool
#print axioms JsProof.Test262.PromiseIdentity.Read.identity
#print axioms JsProof.Test262.PromiseIdentity.Read.handler
#print axioms JsProof.Test262.PromiseIdentity.Read.claim
#print axioms JsProof.Test262.PromiseIdentity.Read.claims
#print axioms JsProof.Test262.PromiseIdentity.Read.custom
#print axioms JsProof.Test262.PromiseIdentity.parse
#print axioms JsProof.Test262.PromiseIdentity.Pass
#print axioms JsProof.Test262.PromiseIdentity.pass
#print axioms JsProof.Test262.PromiseIdentity.Pass.checked
#print axioms JsProof.Test262.PromiseIdentity.Pass.completed
#print axioms JsProof.Test262.PromiseIdentity.Diagnostic
#print axioms JsProof.Test262.PromiseIdentity.diagnose
#print axioms JsProof.Test262.PromiseIdentity.Diagnostic.evidence
#print axioms JsProof.Test262.PromiseIdentity.Tests.sameNative
#print axioms JsProof.Test262.PromiseIdentity.Tests.defaultSpecies
#print axioms JsProof.Test262.PromiseIdentity.Tests.nullOwner
#print axioms JsProof.Test262.PromiseIdentity.Tests.zeroOwner
#print axioms JsProof.Test262.PromiseIdentity.Tests.stringOwner
#print axioms JsProof.Test262.PromiseIdentity.Tests.booleanOwner
#print axioms JsProof.Test262.PromiseIdentity.Tests.wrongIdentity
#print axioms JsProof.Test262.PromiseIdentity.Tests.wrongDefault
#print axioms JsProof.Test262.PromiseIdentity.Tests.failedBeforeRejection
#print axioms JsProof.Test262.PromiseIdentity.Tests.undefinedThis
#print axioms JsProof.Test262.PromiseIdentity.Tests.nullThis
#print axioms JsProof.Test262.PromiseIdentity.Tests.mixed
#print axioms JsProof.Test262.PromiseIdentity.Tests.symbol
#print axioms JsProof.Test262.PromiseIdentity.Tests.symbolTwice
#print axioms JsProof.Test262.PromiseIdentity.Tests.symbolMismatch
#print axioms JsProof.Test262.PromiseIdentity.Tests.override
#print axioms JsProof.Test262.PromiseIdentity.Tests.skipped
#print axioms JsProof.Test262.PromiseIdentity.Tests.ownReject
#print axioms JsProof.Test262.PromiseIdentity.Tests.repeated
#print axioms JsProof.Test262.PromiseIdentity.Tests.cleared
#print axioms JsProof.Test262.PromiseIdentity.Tests.overwrite
#print axioms JsProof.Test262.PromiseIdentity.Tests.bound
#print axioms JsProof.Test262.PromiseIdentity.Tests.wrongSaved
#print axioms JsProof.Test262.PromiseIdentity.Tests.wrongRejected
#print axioms JsProof.Test262.PromiseIdentity.Tests.expectedCall
#print axioms JsProof.Test262.PromiseIdentity.Tests.empty
#print axioms JsProof.Test262.PromiseIdentity.Tests.unbound
#print axioms JsProof.Test262.PromiseIdentity.Tests.secondSymbol
#print axioms JsProof.Test262.PromiseIdentity.Tests.wrongSubject
#print axioms JsProof.Test262.PromiseIdentity.Tests.wrongError
#print axioms JsProof.Test262.PromiseIdentity.Tests.explicitContext
#print axioms JsProof.Test262.PromiseIdentity.Tests.shadowed
#print axioms JsProof.Test262.PromiseIdentity.Tests.wrongCtor
#print axioms JsProof.Test262.PromiseIdentity.Tests.getter
#print axioms JsProof.Test262.PromiseIdentity.Tests.noComparison
#print axioms JsProof.Test262.PromiseIdentity.Tests.badHandler
#print axioms JsProof.Test262.PromiseIdentity.Tests.excess
#print axioms JsProof.Test262.PromiseIdentity.Tests.unboundValue
#print axioms JsProof.Test262.PromiseIdentity.Tests.wrongClaim
#print axioms JsProof.Test262.PromiseIdentity.Tests.extraStatement
#print axioms JsProof.Test262.PromiseIdentity.Tests.closureCapture
#print axioms JsProof.Test262.PromiseIdentity.Tests.unresolved
#print axioms JsProof.Test262.PromiseIdentity.Tests.extraArgument
#print axioms JsProof.Test262.PromiseIdentity.Tests.extraThen
