import Test262Reflexivity
import Test262PromiseBarrierSize
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.PromiseBarrier.Tests

private def verdict (mode : Helpers) (src : String) : String := Id.run do
  let .ok input := lexAll src | return "unsupported"
  let some f := parse input | return "unsupported"
  if f.check mode then return "passed"
  if decide (mode ≠ f.helper) then return "mismatch"
  return "failed"

private def src_firstValue := "var callCount=0;var valuesArray;function Constructor(executor){function resolve(values){callCount+=1;valuesArray=values;assert.sameValue(values[0],1);}executor(resolve,Test262Error.thrower);}Constructor.resolve=function(v){return v;};var p1={then(onFulfilled,onRejected){onFulfilled(1);onFulfilled(2);}};assert.sameValue(callCount,0);Promise.all.call(Constructor,[p1]);assert.sameValue(callCount,1);"
theorem firstValue : verdict false src_firstValue = "passed" := by kernel_rfl

private def src_wrongFirst := "var callCount=0;var valuesArray;function Constructor(executor){function resolve(values){callCount+=1;valuesArray=values;assert.sameValue(values[0],2);}executor(resolve,Test262Error.thrower);}Constructor.resolve=function(v){return v;};var p1={then(onFulfilled,onRejected){onFulfilled(1);onFulfilled(2);}};assert.sameValue(callCount,0);Promise.all.call(Constructor,[p1]);assert.sameValue(callCount,1);"
theorem wrongFirst : verdict false src_wrongFirst = "failed" := by kernel_rfl

private def src_wrongCount := "var callCount=0;var valuesArray;function Constructor(executor){function resolve(values){callCount+=1;valuesArray=values;assert.sameValue(values[0],1);}executor(resolve,Test262Error.thrower);}Constructor.resolve=function(v){return v;};var p1={then(onFulfilled,onRejected){onFulfilled(1);onFulfilled(2);}};assert.sameValue(callCount,0);Promise.all.call(Constructor,[p1]);assert.sameValue(callCount,2);"
theorem wrongCount : verdict false src_wrongCount = "failed" := by kernel_rfl

private def src_earlyCount := "var callCount=0;var valuesArray;function Constructor(executor){function resolve(values){callCount+=1;valuesArray=values;assert.sameValue(values[0],1);}executor(resolve,Test262Error.thrower);}Constructor.resolve=function(v){return v;};var p1={then(onFulfilled,onRejected){onFulfilled(1);onFulfilled(2);}};assert.sameValue(callCount,1);Promise.all.call(Constructor,[p1]);assert.sameValue(callCount,1);"
theorem earlyCount : verdict false src_earlyCount = "failed" := by kernel_rfl

private def src_firstUndefined := "var callCount=0;var valuesArray;function Constructor(executor){function resolve(values){callCount+=1;valuesArray=values;assert.sameValue(values[0],undefined);}executor(resolve,Test262Error.thrower);}Constructor.resolve=function(v){return v;};var p1={then(onFulfilled,onRejected){onFulfilled();onFulfilled(2);}};assert.sameValue(callCount,0);Promise.all.call(Constructor,[p1]);assert.sameValue(callCount,1);"
theorem firstUndefined : verdict false src_firstUndefined = "passed" := by kernel_rfl

private def src_firstUndefinedExplicit := "var callCount=0;var valuesArray;function Constructor(executor){function resolve(values){callCount+=1;valuesArray=values;assert.sameValue(values[0],undefined);}executor(resolve,Test262Error.thrower);}Constructor.resolve=function(v){return v;};var p1={then(onFulfilled,onRejected){onFulfilled(undefined);onFulfilled(2);}};assert.sameValue(callCount,0);Promise.all.call(Constructor,[p1]);assert.sameValue(callCount,1);"
theorem firstUndefinedExplicit : verdict false src_firstUndefinedExplicit = "passed" := by kernel_rfl

private def src_outOfOrder := "var callCount=0;var valuesArray;function Constructor(executor){function resolve(values){callCount+=1;valuesArray=values;assert.sameValue(values[0],1);assert.sameValue(values[1],2);}executor(resolve,Test262Error.thrower);}Constructor.resolve=function(v){return v;};var p1OnFulfilled;var p1={then(onFulfilled,onRejected){p1OnFulfilled=onFulfilled;}};var p2={then(onFulfilled,onRejected){onFulfilled(2);onFulfilled(5);}};assert.sameValue(callCount,0);Promise.all.call(Constructor,[p1,p2]);assert.sameValue(callCount,0);assert.sameValue(p1OnFulfilled(1),undefined);assert.sameValue(callCount,1);p1OnFulfilled(9);assert.sameValue(valuesArray[0],1);"
theorem outOfOrder : verdict false src_outOfOrder = "passed" := by kernel_rfl

private def src_wrongSourceOrder := "var callCount=0;var valuesArray;function Constructor(executor){function resolve(values){callCount+=1;valuesArray=values;assert.sameValue(values[0],1);assert.sameValue(values[1],2);}executor(resolve,Test262Error.thrower);}Constructor.resolve=function(v){return v;};var p1OnFulfilled;var p1={then(onFulfilled,onRejected){p1OnFulfilled=onFulfilled;}};var p2={then(onFulfilled,onRejected){onFulfilled(2);onFulfilled(5);}};assert.sameValue(callCount,0);Promise.all.call(Constructor,[p2,p1]);assert.sameValue(callCount,0);assert.sameValue(p1OnFulfilled(1),undefined);assert.sameValue(callCount,1);p1OnFulfilled(9);assert.sameValue(valuesArray[0],1);"
theorem wrongSourceOrder : verdict false src_wrongSourceOrder = "failed" := by kernel_rfl

private def src_wrongLateValue := "var callCount=0;var valuesArray;function Constructor(executor){function resolve(values){callCount+=1;valuesArray=values;assert.sameValue(values[0],1);assert.sameValue(values[1],2);}executor(resolve,Test262Error.thrower);}Constructor.resolve=function(v){return v;};var p1OnFulfilled;var p1={then(onFulfilled,onRejected){p1OnFulfilled=onFulfilled;}};var p2={then(onFulfilled,onRejected){onFulfilled(2);onFulfilled(5);}};assert.sameValue(callCount,0);Promise.all.call(Constructor,[p1,p2]);assert.sameValue(callCount,0);assert.sameValue(p1OnFulfilled(1),undefined);assert.sameValue(callCount,1);p1OnFulfilled(9);assert.sameValue(valuesArray[0],9);"
theorem wrongLateValue : verdict false src_wrongLateValue = "failed" := by kernel_rfl

private def src_premature := "var callCount=0;var valuesArray;function Constructor(executor){function resolve(values){callCount+=1;valuesArray=values;assert.sameValue(values[0],1);assert.sameValue(values[1],2);}executor(resolve,Test262Error.thrower);}Constructor.resolve=function(v){return v;};var p1OnFulfilled;var p1={then(onFulfilled,onRejected){p1OnFulfilled=onFulfilled;}};var p2={then(onFulfilled,onRejected){onFulfilled(2);onFulfilled(5);}};assert.sameValue(callCount,0);Promise.all.call(Constructor,[p1,p2]);assert.sameValue(callCount,1);assert.sameValue(p1OnFulfilled(1),undefined);assert.sameValue(callCount,1);p1OnFulfilled(9);assert.sameValue(valuesArray[0],1);"
theorem premature : verdict false src_premature = "failed" := by kernel_rfl

private def src_neverFilled := "var callCount=0;var valuesArray;function Constructor(executor){function resolve(values){callCount+=1;valuesArray=values;assert.sameValue(values[0],1);assert.sameValue(values[1],2);}executor(resolve,Test262Error.thrower);}Constructor.resolve=function(v){return v;};var p1OnFulfilled;var p1={then(onFulfilled,onRejected){p1OnFulfilled=onFulfilled;}};var p2={then(onFulfilled,onRejected){onFulfilled(2);onFulfilled(5);}};assert.sameValue(callCount,0);Promise.all.call(Constructor,[p1,p2]);assert.sameValue(callCount,0);"
theorem neverFilled : verdict false src_neverFilled = "passed" := by kernel_rfl

private def src_sameTwice := "var callCount=0;var valuesArray;function Constructor(executor){function resolve(values){callCount+=1;valuesArray=values;assert.sameValue(values.length,2);}executor(resolve,Test262Error.thrower);}Constructor.resolve=function(v){return v;};var p1={then(onFulfilled,onRejected){onFulfilled(7);assert.sameValue(callCount,0);}};assert.sameValue(callCount,0);Promise.all.call(Constructor,[p1,p1]);assert.sameValue(callCount,1);"
theorem sameTwice : verdict false src_sameTwice = "passed" := by kernel_rfl

private def src_earlyRelease := "var callCount=0;var valuesArray;function Constructor(executor){function resolve(values){callCount+=1;valuesArray=values;assert.sameValue(values.length,2);}executor(resolve,Test262Error.thrower);}Constructor.resolve=function(v){return v;};var p1={then(onFulfilled,onRejected){onFulfilled(7);assert.sameValue(callCount,1);}};assert.sameValue(callCount,0);Promise.all.call(Constructor,[p1,p1]);assert.sameValue(callCount,1);"
theorem earlyRelease : verdict false src_earlyRelease = "failed" := by kernel_rfl

private def src_distinctSlotCount := "var callCount=0;var valuesArray;function Constructor(executor){function resolve(values){callCount+=1;valuesArray=values;assert.sameValue(values.length,1);}executor(resolve,Test262Error.thrower);}Constructor.resolve=function(v){return v;};var p1={then(onFulfilled,onRejected){onFulfilled(7);assert.sameValue(callCount,0);}};assert.sameValue(callCount,0);Promise.all.call(Constructor,[p1,p1]);assert.sameValue(callCount,1);"
theorem distinctSlotCount : verdict false src_distinctSlotCount = "failed" := by kernel_rfl

private def src_oneGuard := "var callCount=0;var valuesArray;function Constructor(executor){function resolve(values){callCount+=1;valuesArray=values;checkSettledPromises(values,[{status:'fulfilled',value:1}]);}executor(resolve,Test262Error.thrower);}Constructor.resolve=function(v){return v;};var p1={then(onFulfilled,onRejected){onFulfilled(1);onRejected(2);}};assert.sameValue(callCount,0);Promise.allSettled.call(Constructor,[p1]);assert.sameValue(callCount,1);"
theorem oneGuard : verdict true src_oneGuard = "passed" := by kernel_rfl

private def src_oneGuardReversed := "var callCount=0;var valuesArray;function Constructor(executor){function resolve(values){callCount+=1;valuesArray=values;checkSettledPromises(values,[{status:'rejected',reason:2}]);}executor(resolve,Test262Error.thrower);}Constructor.resolve=function(v){return v;};var p1={then(onFulfilled,onRejected){onRejected(2);onFulfilled(1);}};assert.sameValue(callCount,0);Promise.allSettled.call(Constructor,[p1]);assert.sameValue(callCount,1);"
theorem oneGuardReversed : verdict true src_oneGuardReversed = "passed" := by kernel_rfl

private def src_wrongStatus := "var callCount=0;var valuesArray;function Constructor(executor){function resolve(values){callCount+=1;valuesArray=values;checkSettledPromises(values,[{status:'rejected',reason:1}]);}executor(resolve,Test262Error.thrower);}Constructor.resolve=function(v){return v;};var p1={then(onFulfilled,onRejected){onFulfilled(1);onRejected(2);}};assert.sameValue(callCount,0);Promise.allSettled.call(Constructor,[p1]);assert.sameValue(callCount,1);"
theorem wrongStatus : verdict true src_wrongStatus = "failed" := by kernel_rfl

private def src_wrongSettledValue := "var callCount=0;var valuesArray;function Constructor(executor){function resolve(values){callCount+=1;valuesArray=values;checkSettledPromises(values,[{status:'fulfilled',value:2}]);}executor(resolve,Test262Error.thrower);}Constructor.resolve=function(v){return v;};var p1={then(onFulfilled,onRejected){onFulfilled(1);onRejected(2);}};assert.sameValue(callCount,0);Promise.allSettled.call(Constructor,[p1]);assert.sameValue(callCount,1);"
theorem wrongSettledValue : verdict true src_wrongSettledValue = "failed" := by kernel_rfl

private def src_lateAggregate := "var callCount=0;var errorArray;function Constructor(executor){function reject(error){callCount+=1;errorArray=error.errors;assert(error instanceof AggregateError);assert(Array.isArray(error.errors));assert.sameValue(error.errors.length,1);}executor(Test262Error.thrower,reject);}Constructor.resolve=function(v){return v;};var p1OnRejected;var p1={then(onFulfilled,onRejected){p1OnRejected=onRejected;}};Promise.any.call(Constructor,[p1]);assert.sameValue(callCount,0);p1OnRejected(1);p1OnRejected(2);assert.sameValue(callCount,1);assert.sameValue(errorArray[0],1);"
theorem lateAggregate : verdict false src_lateAggregate = "passed" := by kernel_rfl

private def src_syncAggregate := "var callCount=0;var errorArray;function Constructor(executor){function reject(error){callCount+=1;errorArray=error.errors;assert(error instanceof AggregateError);assert(Array.isArray(error.errors));assert.sameValue(error.errors.length,1);}executor(Test262Error.thrower,reject);}Constructor.resolve=function(v){return v;};var p1OnRejected;var p1={then(onFulfilled,onRejected){p1OnRejected=onRejected;onRejected(1);}};Promise.any.call(Constructor,[p1]);assert.sameValue(callCount,1);p1OnRejected(1);p1OnRejected(2);assert.sameValue(callCount,1);assert.sameValue(errorArray[0],1);"
theorem syncAggregate : verdict false src_syncAggregate = "passed" := by kernel_rfl

private def src_wrongError := "var callCount=0;var errorArray;function Constructor(executor){function reject(error){callCount+=1;errorArray=error.errors;assert(error instanceof AggregateError);assert(Array.isArray(error.errors));assert.sameValue(error.errors.length,1);}executor(Test262Error.thrower,reject);}Constructor.resolve=function(v){return v;};var p1OnRejected;var p1={then(onFulfilled,onRejected){p1OnRejected=onRejected;}};Promise.any.call(Constructor,[p1]);assert.sameValue(callCount,0);p1OnRejected(1);p1OnRejected(2);assert.sameValue(callCount,1);assert.sameValue(errorArray[0],2);"
theorem wrongError : verdict false src_wrongError = "failed" := by kernel_rfl

private def src_position := "function rejectFunction(){}function Constructor(executor){executor(rejectFunction,Test262Error.thrower);}Constructor.resolve=function(v){return v;};var callCount1=0,callCount2=0;var p1={then(onFulfilled,onRejected){callCount1+=1;assert.sameValue(onFulfilled,rejectFunction);}};Promise.race.call(Constructor,[p1]);assert.sameValue(callCount1,1);"
theorem position : verdict false src_position = "passed" := by kernel_rfl

private def src_positionAny := "function rejectFunction(){}function Constructor(executor){executor(rejectFunction,Test262Error.thrower);}Constructor.resolve=function(v){return v;};var callCount1=0,callCount2=0;var p1={then(onFulfilled,onRejected){callCount1+=1;assert.sameValue(onFulfilled,rejectFunction);}};Promise.any.call(Constructor,[p1]);assert.sameValue(callCount1,1);"
theorem positionAny : verdict false src_positionAny = "passed" := by kernel_rfl

private def src_badIdentity := "function rejectFunction(){}function Constructor(executor){executor(rejectFunction,Test262Error.thrower);}Constructor.resolve=function(v){return v;};var callCount1=0,callCount2=0;var p1={then(onFulfilled,onRejected){callCount1+=1;assert.sameValue(onRejected,rejectFunction);}};Promise.race.call(Constructor,[p1]);assert.sameValue(callCount1,1);"
theorem badIdentity : verdict false src_badIdentity = "failed" := by kernel_rfl

private def src_allocatedIdentity := "function rejectFunction(){}function Constructor(executor){executor(rejectFunction,Test262Error.thrower);}Constructor.resolve=function(v){return v;};var callCount1=0,callCount2=0;var p1={then(onFulfilled,onRejected){callCount1+=1;assert.sameValue(onFulfilled,rejectFunction);}};Promise.all.call(Constructor,[p1]);assert.sameValue(callCount1,1);"
theorem allocatedIdentity : verdict false src_allocatedIdentity = "failed" := by kernel_rfl

private def src_directTwice := "var callCount=0;var sequence=[];function Constructor(executor){function resolve(value){callCount+=1;sequence.push(value);}executor(resolve,Test262Error.thrower);}Constructor.resolve=function(v){return v;};var pResolve;var p1={then(onFulfilled,onRejected){pResolve=onFulfilled;}};Promise.race.call(Constructor,[p1]);pResolve(1);pResolve(2);assert.sameValue(callCount,2);checkSequence(sequence);"
theorem directTwice : verdict true src_directTwice = "passed" := by kernel_rfl

private def src_directAny := "var callCount=0;var sequence=[];function Constructor(executor){function resolve(value){callCount+=1;sequence.push(value);}executor(resolve,Test262Error.thrower);}Constructor.resolve=function(v){return v;};var pResolve;var p1={then(onFulfilled,onRejected){pResolve=onFulfilled;}};Promise.any.call(Constructor,[p1]);pResolve(1);pResolve(2);assert.sameValue(callCount,2);checkSequence(sequence);"
theorem directAny : verdict true src_directAny = "passed" := by kernel_rfl

private def src_directNotOnce := "var callCount=0;var sequence=[];function Constructor(executor){function resolve(value){callCount+=1;sequence.push(value);}executor(resolve,Test262Error.thrower);}Constructor.resolve=function(v){return v;};var pResolve;var p1={then(onFulfilled,onRejected){pResolve=onFulfilled;}};Promise.race.call(Constructor,[p1]);pResolve(1);pResolve(2);assert.sameValue(callCount,1);checkSequence(sequence);"
theorem directNotOnce : verdict true src_directNotOnce = "failed" := by kernel_rfl

private def src_sequenceCheck := "var callCount=0;var sequence=[];function Constructor(executor){function resolve(value){callCount+=1;sequence.push(value);}executor(resolve,Test262Error.thrower);}Constructor.resolve=function(v){return v;};var pResolve;var p1={then(onFulfilled,onRejected){pResolve=onFulfilled;}};Promise.race.call(Constructor,[p1]);pResolve(1);pResolve(1);assert.sameValue(callCount,2);checkSequence(sequence);"
theorem sequenceCheck : verdict true src_sequenceCheck = "failed" := by kernel_rfl

private def src_errorIdentity := "let rejectCallCount=0;let returnValue={};let error=new Test262Error();function Constructor(executor){function reject(value){assert.sameValue(value,error);rejectCallCount+=1;return returnValue;}executor(()=>{throw error},reject);}Constructor.resolve=function(v){return v;};Constructor.reject=function(v){return v;};let pOnRejected;let p={then(onResolved,onRejected){pOnRejected=onRejected;onResolved();}};Promise.allSettled.call(Constructor,[p]);assert.sameValue(pOnRejected(),undefined);assert.sameValue(rejectCallCount,1);"
theorem errorIdentity : verdict false src_errorIdentity = "passed" := by kernel_rfl

private def src_twiceReject := "let rejectCallCount=0;let returnValue={};let error=new Test262Error();function Constructor(executor){function reject(value){assert.sameValue(value,error);rejectCallCount+=1;return returnValue;}executor(()=>{throw error},reject);}Constructor.resolve=function(v){return v;};Constructor.reject=function(v){return v;};let pOnRejected;let p={then(onResolved,onRejected){pOnRejected=onRejected;onResolved();}};Promise.allSettled.call(Constructor,[p]);assert.sameValue(pOnRejected(),undefined);assert.sameValue(rejectCallCount,2);"
theorem twiceReject : verdict false src_twiceReject = "failed" := by kernel_rfl

private def src_ignoredOnRejected := "let rejectCallCount=0;let returnValue={};let error=new Test262Error();function Constructor(executor){function reject(value){assert.sameValue(value,error);rejectCallCount+=1;return returnValue;}executor(()=>{throw error},reject);}Constructor.resolve=function(v){return v;};Constructor.reject=function(v){return v;};let pOnRejected;let p={then(onResolved,onRejected){pOnRejected=onRejected;onResolved();onRejected();}};Promise.allSettled.call(Constructor,[p]);assert.sameValue(pOnRejected(),undefined);assert.sameValue(rejectCallCount,1);"
theorem ignoredOnRejected : verdict false src_ignoredOnRejected = "passed" := by kernel_rfl

private def src_missingHelper := "var callCount=0;var valuesArray;function Constructor(executor){function resolve(values){callCount+=1;valuesArray=values;checkSettledPromises(values,[{status:'fulfilled',value:1}]);}executor(resolve,Test262Error.thrower);}Constructor.resolve=function(v){return v;};var p1={then(onFulfilled,onRejected){onFulfilled(1);onRejected(2);}};assert.sameValue(callCount,0);Promise.allSettled.call(Constructor,[p1]);assert.sameValue(callCount,1);"
theorem missingHelper : verdict false src_missingHelper = "mismatch" := by kernel_rfl

private def src_unexpectedHelper := "var callCount=0;var valuesArray;function Constructor(executor){function resolve(values){callCount+=1;valuesArray=values;assert.sameValue(values[0],1);}executor(resolve,Test262Error.thrower);}Constructor.resolve=function(v){return v;};var p1={then(onFulfilled,onRejected){onFulfilled(1);onFulfilled(2);}};assert.sameValue(callCount,0);Promise.all.call(Constructor,[p1]);assert.sameValue(callCount,1);"
theorem unexpectedHelper : verdict true src_unexpectedHelper = "mismatch" := by kernel_rfl

private def src_sequenceNoBind := "var callCount=0;var valuesArray;function Constructor(executor){function resolve(values){callCount+=1;valuesArray=values;assert.sameValue(values[0],1);}executor(resolve,Test262Error.thrower);}Constructor.resolve=function(v){return v;};var p1={then(onFulfilled,onRejected){onFulfilled(1);onFulfilled(2);}};assert.sameValue(callCount,0);Promise.all.call(Constructor,[p1]);assert.sameValue(callCount,1);checkSequence(sequence);"
theorem sequenceNoBind : verdict true src_sequenceNoBind = "unsupported" := by kernel_rfl

private def src_noExpected := "var callCount=0;var valuesArray;function Constructor(executor){function resolve(values){callCount+=1;valuesArray=values;checkSettledPromises(values,expected);}executor(resolve,Test262Error.thrower);}Constructor.resolve=function(v){return v;};var p1={then(onFulfilled,onRejected){onFulfilled(1);onRejected(2);}};assert.sameValue(callCount,0);Promise.allSettled.call(Constructor,[p1]);assert.sameValue(callCount,1);"
theorem noExpected : verdict true src_noExpected = "unsupported" := by kernel_rfl

private def src_wrongPair := "var callCount=0;var valuesArray;function Constructor(executor){function resolve(values){callCount+=1;valuesArray=values;checkSettledPromises(values,[{status:'fulfilled',reason:1}]);}executor(resolve,Test262Error.thrower);}Constructor.resolve=function(v){return v;};var p1={then(onFulfilled,onRejected){onFulfilled(1);onRejected(2);}};assert.sameValue(callCount,0);Promise.allSettled.call(Constructor,[p1]);assert.sameValue(callCount,1);"
theorem wrongPair : verdict true src_wrongPair = "unsupported" := by kernel_rfl

private def src_extraField := "var callCount=0;var valuesArray;function Constructor(executor){function resolve(values){callCount+=1;valuesArray=values;checkSettledPromises(values,[{status:'fulfilled',value:1,other:0}]);}executor(resolve,Test262Error.thrower);}Constructor.resolve=function(v){return v;};var p1={then(onFulfilled,onRejected){onFulfilled(1);onRejected(2);}};assert.sameValue(callCount,0);Promise.allSettled.call(Constructor,[p1]);assert.sameValue(callCount,1);"
theorem extraField : verdict true src_extraField = "unsupported" := by kernel_rfl

private def src_wrongKeys := "var callCount=0;var valuesArray;function Constructor(executor){function resolve(values){callCount+=1;valuesArray=values;checkSettledPromises(values,[{value:'fulfilled',value:1}]);}executor(resolve,Test262Error.thrower);}Constructor.resolve=function(v){return v;};var p1={then(onFulfilled,onRejected){onFulfilled(1);onRejected(2);}};assert.sameValue(callCount,0);Promise.allSettled.call(Constructor,[p1]);assert.sameValue(callCount,1);"
theorem wrongKeys : verdict true src_wrongKeys = "unsupported" := by kernel_rfl

private def src_invalidArrow := "let rejectCallCount=0;let returnValue={};let error=new Test262Error();function Constructor(executor){function reject(value){assert.sameValue(value,error);rejectCallCount+=1;return returnValue;}executor(()\n=>{throw error},reject);}Constructor.resolve=function(v){return v;};Constructor.reject=function(v){return v;};let pOnRejected;let p={then(onResolved,onRejected){pOnRejected=onRejected;onResolved();}};Promise.allSettled.call(Constructor,[p]);assert.sameValue(pOnRejected(),undefined);assert.sameValue(rejectCallCount,1);"
theorem invalidArrow : verdict false src_invalidArrow = "unsupported" := by kernel_rfl

private def src_invalidThrow := "let rejectCallCount=0;let returnValue={};let error=new Test262Error();function Constructor(executor){function reject(value){assert.sameValue(value,error);rejectCallCount+=1;return returnValue;}executor(()=>{throw\nerror},reject);}Constructor.resolve=function(v){return v;};Constructor.reject=function(v){return v;};let pOnRejected;let p={then(onResolved,onRejected){pOnRejected=onRejected;onResolved();}};Promise.allSettled.call(Constructor,[p]);assert.sameValue(pOnRejected(),undefined);assert.sameValue(rejectCallCount,1);"
theorem invalidThrow : verdict false src_invalidThrow = "unsupported" := by kernel_rfl

private def src_invalidCapturedReturn := "let rejectCallCount=0;let returnValue={};let error=new Test262Error();function Constructor(executor){function reject(value){assert.sameValue(value,error);rejectCallCount+=1;return\nreturnValue;}executor(()=>{throw error},reject);}Constructor.resolve=function(v){return v;};Constructor.reject=function(v){return v;};let pOnRejected;let p={then(onResolved,onRejected){pOnRejected=onRejected;onResolved();}};Promise.allSettled.call(Constructor,[p]);assert.sameValue(pOnRejected(),undefined);assert.sameValue(rejectCallCount,1);"
theorem invalidCapturedReturn : verdict false src_invalidCapturedReturn = "unsupported" := by kernel_rfl

private def src_wrongReturn := "let rejectCallCount=0;let returnValue={};let error=new Test262Error();function Constructor(executor){function reject(value){assert.sameValue(value,error);rejectCallCount+=1;return error;}executor(()=>{throw error},reject);}Constructor.resolve=function(v){return v;};Constructor.reject=function(v){return v;};let pOnRejected;let p={then(onResolved,onRejected){pOnRejected=onRejected;onResolved();}};Promise.allSettled.call(Constructor,[p]);assert.sameValue(pOnRejected(),undefined);assert.sameValue(rejectCallCount,1);"
theorem wrongReturn : verdict false src_wrongReturn = "unsupported" := by kernel_rfl

private def src_misboundInput := "let rejectCallCount=0;let returnValue={};let error=new Test262Error();function Constructor(executor){function reject(value){assert.sameValue(value,error);rejectCallCount+=1;return returnValue;}executor(()=>{throw error},reject);}Constructor.resolve=function(v){return v;};Constructor.reject=function(v){return v;};let pOnRejected;let p={then(onResolved,onRejected){pOnRejected=onRejected;onFulfilled();}};Promise.allSettled.call(Constructor,[p]);assert.sameValue(pOnRejected(),undefined);assert.sameValue(rejectCallCount,1);"
theorem misboundInput : verdict false src_misboundInput = "unsupported" := by kernel_rfl

private def src_shadowedCallback := "var callCount=0;var valuesArray;function Constructor(executor){function resolve(values){callCount+=1;valuesArray=values;assert.sameValue(values[0],1);}executor(resolve,Test262Error.thrower);}Constructor.resolve=function(v){return v;};var p1={then(callCount,onRejected){onFulfilled(1);onFulfilled(2);}};assert.sameValue(callCount,0);Promise.all.call(Constructor,[p1]);assert.sameValue(callCount,1);"
theorem shadowedCallback : verdict false src_shadowedCallback = "unsupported" := by kernel_rfl

private def src_parameterAlias := "var callCount=0;var valuesArray;function Constructor(executor){function resolve(values){callCount+=1;valuesArray=values;assert.sameValue(values[0],1);}executor(resolve,Test262Error.thrower);}Constructor.resolve=function(v){return v;};var p1={then(onFulfilled,onFulfilled){onFulfilled(1);onFulfilled(2);}};assert.sameValue(callCount,0);Promise.all.call(Constructor,[p1]);assert.sameValue(callCount,1);"
theorem parameterAlias : verdict false src_parameterAlias = "unsupported" := by kernel_rfl

private def src_aliasCapture := "var callCount=0;var valuesArray;function Constructor(executor){function resolve(values){callCount+=1;valuesArray=values;assert.sameValue(values[0],1);assert.sameValue(values[1],2);}executor(resolve,Test262Error.thrower);}Constructor.resolve=function(v){return v;};var p1OnFulfilled,p1OnFulfilled;var p1={then(onFulfilled,onRejected){p1OnFulfilled=onFulfilled;}};var p2={then(onFulfilled,onRejected){onFulfilled(2);onFulfilled(5);}};assert.sameValue(callCount,0);Promise.all.call(Constructor,[p1,p2]);assert.sameValue(callCount,0);assert.sameValue(p1OnFulfilled(1),undefined);assert.sameValue(callCount,1);p1OnFulfilled(9);assert.sameValue(valuesArray[0],1);"
theorem aliasCapture : verdict false src_aliasCapture = "unsupported" := by kernel_rfl

private def src_duplicateSlotKey := "let rejectCallCount=0;let returnValue={};let error=new Test262Error();function Constructor(executor){function reject(value){assert.sameValue(value,error);rejectCallCount+=1;return returnValue;}executor(()=>{throw error},reject);}Constructor.resolve=function(v){return v;};Constructor.reject=function(v){return v;};let pOnRejected,pReject;let p={then(onResolved,onRejected){pOnRejected=onRejected;onResolved();}};Promise.allSettled.call(Constructor,[p]);assert.sameValue(pOnRejected(),undefined);assert.sameValue(rejectCallCount,1);"
theorem duplicateSlotKey : verdict false src_duplicateSlotKey = "unsupported" := by kernel_rfl

private def src_undeclared := "var callCount=0;var valuesArray;function Constructor(executor){function resolve(values){callCount+=1;valuesArray=values;assert.sameValue(values[0],1);assert.sameValue(values[1],2);}executor(resolve,Test262Error.thrower);}Constructor.resolve=function(v){return v;};var p1={then(onFulfilled,onRejected){p1OnFulfilled=onFulfilled;}};var p2={then(onFulfilled,onRejected){onFulfilled(2);onFulfilled(5);}};assert.sameValue(callCount,0);Promise.all.call(Constructor,[p1,p2]);assert.sameValue(callCount,0);assert.sameValue(p1OnFulfilled(1),undefined);assert.sameValue(callCount,1);p1OnFulfilled(9);assert.sameValue(valuesArray[0],1);"
theorem undeclared : verdict false src_undeclared = "unsupported" := by kernel_rfl

private def src_scopeLeak := "var callCount=0;var valuesArray;function Constructor(executor){function resolve(values){callCount+=1;valuesArray=values;assert.sameValue(values[0],1);assert.sameValue(values[1],2);}executor(resolve,Test262Error.thrower);}Constructor.resolve=function(v){return v;};var p1OnFulfilled;var p1={then(onFulfilled,onRejected){p1OnFulfilled=onFulfilled;}};var p2={then(onFulfilled,onRejected){onFulfilled(2);onFulfilled(5);}};assert.sameValue(callCount,0);Promise.all.call(Constructor,[p1,p2]);assert.sameValue(callCount,0);assert.sameValue(p1OnFulfilled(1),undefined);assert.sameValue(callCount,1);onFulfilled(9);assert.sameValue(valuesArray[0],1);"
theorem scopeLeak : verdict false src_scopeLeak = "unsupported" := by kernel_rfl

private def src_unboundItem := "var callCount=0;var valuesArray;function Constructor(executor){function resolve(values){callCount+=1;valuesArray=values;assert.sameValue(values[0],1);}executor(resolve,Test262Error.thrower);}Constructor.resolve=function(v){return v;};var p1={then(onFulfilled,onRejected){onFulfilled(1);onFulfilled(2);}};assert.sameValue(callCount,0);Promise.all.call(Constructor,[p2]);assert.sameValue(callCount,1);"
theorem unboundItem : verdict false src_unboundItem = "unsupported" := by kernel_rfl

private def src_arrayHoles := "var callCount=0;var valuesArray;function Constructor(executor){function resolve(values){callCount+=1;valuesArray=values;assert.sameValue(values[0],1);}executor(resolve,Test262Error.thrower);}Constructor.resolve=function(v){return v;};var p1={then(onFulfilled,onRejected){onFulfilled(1);onFulfilled(2);}};assert.sameValue(callCount,0);Promise.all.call(Constructor,[,p1]);assert.sameValue(callCount,1);"
theorem arrayHoles : verdict false src_arrayHoles = "unsupported" := by kernel_rfl

private def src_spreadItems := "var callCount=0;var valuesArray;function Constructor(executor){function resolve(values){callCount+=1;valuesArray=values;assert.sameValue(values[0],1);}executor(resolve,Test262Error.thrower);}Constructor.resolve=function(v){return v;};var p1={then(onFulfilled,onRejected){onFulfilled(1);onFulfilled(2);}};assert.sameValue(callCount,0);Promise.all.call(Constructor,[...p1]);assert.sameValue(callCount,1);"
theorem spreadItems : verdict false src_spreadItems = "unsupported" := by kernel_rfl

private def src_missingGet := "var callCount=0;var valuesArray;function Constructor(executor){function resolve(values){callCount+=1;valuesArray=values;assert.sameValue(values[0],1);}executor(resolve,Test262Error.thrower);}var p1={then(onFulfilled,onRejected){onFulfilled(1);onFulfilled(2);}};assert.sameValue(callCount,0);Promise.all.call(Constructor,[p1]);assert.sameValue(callCount,1);"
theorem missingGet : verdict false src_missingGet = "unsupported" := by kernel_rfl

private def src_resolverBreak := "var callCount=0;var valuesArray;function Constructor(executor){function resolve(values){callCount+=1;valuesArray=values;assert.sameValue(values[0],1);}executor(resolve,Test262Error.thrower);}Constructor.resolve=function(v){return\nv;};var p1={then(onFulfilled,onRejected){onFulfilled(1);onFulfilled(2);}};assert.sameValue(callCount,0);Promise.all.call(Constructor,[p1]);assert.sameValue(callCount,1);"
theorem resolverBreak : verdict false src_resolverBreak = "unsupported" := by kernel_rfl

private def src_nonIdentity := "var callCount=0;var valuesArray;function Constructor(executor){function resolve(values){callCount+=1;valuesArray=values;assert.sameValue(values[0],1);}executor(resolve,Test262Error.thrower);}Constructor.resolve=function(v){return undefined;};var p1={then(onFulfilled,onRejected){onFulfilled(1);onFulfilled(2);}};assert.sameValue(callCount,0);Promise.all.call(Constructor,[p1]);assert.sameValue(callCount,1);"
theorem nonIdentity : verdict false src_nonIdentity = "unsupported" := by kernel_rfl

private def src_extraStep := "var callCount=0;var valuesArray;function Constructor(executor){function resolve(values){callCount+=1;valuesArray=values;assert.sameValue(values[0],1);}executor(resolve,Test262Error.thrower);}Constructor.resolve=function(v){return v;};var p1={then(onFulfilled,onRejected){onFulfilled(1);onFulfilled(2);}};assert.sameValue(callCount,0);Promise.all.call(Constructor,[p1]);assert.sameValue(callCount,1);throw 0;"
theorem extraStep : verdict false src_extraStep = "unsupported" := by kernel_rfl

private def src_noCalls := "var callCount=0;var valuesArray;function Constructor(executor){function resolve(values){valuesArray=values;assert.sameValue(values[0],1);}executor(resolve,Test262Error.thrower);}Constructor.resolve=function(v){return v;};var p1={then(onFulfilled,onRejected){onFulfilled(1);onFulfilled(2);}};assert.sameValue(callCount,0);Promise.all.call(Constructor,[p1]);assert.sameValue(callCount,1);"
theorem noCalls : verdict false src_noCalls = "unsupported" := by kernel_rfl

private def src_splitIncrement := "var callCount=0;var valuesArray;function Constructor(executor){function resolve(values){callCount+ =1;valuesArray=values;assert.sameValue(values[0],1);}executor(resolve,Test262Error.thrower);}Constructor.resolve=function(v){return v;};var p1={then(onFulfilled,onRejected){onFulfilled(1);onFulfilled(2);}};assert.sameValue(callCount,0);Promise.all.call(Constructor,[p1]);assert.sameValue(callCount,1);"
theorem splitIncrement : verdict false src_splitIncrement = "unsupported" := by kernel_rfl

private def src_extraArgs := "var callCount=0;var valuesArray;function Constructor(executor){function resolve(values){callCount+=1;valuesArray=values;assert.sameValue(values[0],1);}executor(resolve,Test262Error.thrower);}Constructor.resolve=function(v){return v;};var p1={then(onFulfilled,onRejected){onFulfilled(1,2);onFulfilled(2);}};assert.sameValue(callCount,0);Promise.all.call(Constructor,[p1]);assert.sameValue(callCount,1);"
theorem extraArgs : verdict false src_extraArgs = "unsupported" := by kernel_rfl

private def src_wrongCaller := "var callCount=0;var valuesArray;function Constructor(executor){function resolve(values){callCount+=1;valuesArray=values;assert.sameValue(values[0],1);}executor(resolve,Test262Error.thrower);}Constructor.resolve=function(v){return v;};var p1={then(onFulfilled,onRejected){onFulfilled(1);onFulfilled(2);}};assert.sameValue(callCount,0);Promise.all.call(Promise,[p1]);assert.sameValue(callCount,1);"
theorem wrongCaller : verdict false src_wrongCaller = "unsupported" := by kernel_rfl

private def src_trailingDigits := "var callCount=0;var valuesArray;function Constructor(executor){function resolve(values){callCount+=1;valuesArray=values;assert.sameValue(values[0],1);}executor(resolve,Test262Error.thrower);}Constructor.resolve=function(v){return v;};var p1={then(onFulfilled,onRejected){onFulfilled(01);onFulfilled(2);}};assert.sameValue(callCount,0);Promise.all.call(Constructor,[p1]);assert.sameValue(callCount,1);"
theorem trailingDigits : verdict false src_trailingDigits = "unsupported" := by kernel_rfl

private def src_shadowedRealm := "var Promise;var callCount=0;var valuesArray;function Constructor(executor){function resolve(values){callCount+=1;valuesArray=values;assert.sameValue(values[0],1);}executor(resolve,Test262Error.thrower);}Constructor.resolve=function(v){return v;};var p1={then(onFulfilled,onRejected){onFulfilled(1);onFulfilled(2);}};assert.sameValue(callCount,0);Promise.all.call(Constructor,[p1]);assert.sameValue(callCount,1);"
theorem shadowedRealm : verdict false src_shadowedRealm = "unsupported" := by kernel_rfl

end JsProof.Test262.PromiseBarrier.Tests

#print axioms JsProof.Test262.PromiseBarrier.Helpers
#print axioms JsProof.Test262.PromiseBarrier.Tokens
#print axioms JsProof.Test262.PromiseBarrier.Reader
#print axioms JsProof.Test262.PromiseBarrier.lexAll
#print axioms JsProof.Test262.PromiseBarrier.Method
#print axioms JsProof.Test262.PromiseBarrier.Method.aggregate
#print axioms JsProof.Test262.PromiseBarrier.Atom
#print axioms JsProof.Test262.PromiseBarrier.Answer
#print axioms JsProof.Test262.PromiseBarrier.Callback
#print axioms JsProof.Test262.PromiseBarrier.Method.callback
#print axioms JsProof.Test262.PromiseBarrier.Callback.guardIndex
#print axioms JsProof.Test262.PromiseBarrier.Method.distinct
#print axioms JsProof.Test262.PromiseBarrier.Method.identity
#print axioms JsProof.Test262.PromiseBarrier.settled_shared
#print axioms JsProof.Test262.PromiseBarrier.Key
#print axioms JsProof.Test262.PromiseBarrier.Ref
#print axioms JsProof.Test262.PromiseBarrier.ArrayRef
#print axioms JsProof.Test262.PromiseBarrier.Observation
#print axioms JsProof.Test262.PromiseBarrier.Observation.helper
#print axioms JsProof.Test262.PromiseBarrier.Command
#print axioms JsProof.Test262.PromiseBarrier.Save
#print axioms JsProof.Test262.PromiseBarrier.Handler
#print axioms JsProof.Test262.PromiseBarrier.File
#print axioms JsProof.Test262.PromiseBarrier.Handler.helper
#print axioms JsProof.Test262.PromiseBarrier.Command.helper
#print axioms JsProof.Test262.PromiseBarrier.File.helper
#print axioms JsProof.Test262.PromiseBarrier.Cells
#print axioms JsProof.Test262.PromiseBarrier.holes
#print axioms JsProof.Test262.PromiseBarrier.slot
#print axioms JsProof.Test262.PromiseBarrier.fill
#print axioms JsProof.Test262.PromiseBarrier.collect
#print axioms JsProof.Test262.PromiseBarrier.holes_append
#print axioms JsProof.Test262.PromiseBarrier.slot_append
#print axioms JsProof.Test262.PromiseBarrier.slot_fresh
#print axioms JsProof.Test262.PromiseBarrier.fill_exists
#print axioms JsProof.Test262.PromiseBarrier.Committed
#print axioms JsProof.Test262.PromiseBarrier.committed
#print axioms JsProof.Test262.PromiseBarrier.Committed.stable
#print axioms JsProof.Test262.PromiseBarrier.collect_iff
#print axioms JsProof.Test262.PromiseBarrier.holes_zero
#print axioms JsProof.Test262.PromiseBarrier.Gate
#print axioms JsProof.Test262.PromiseBarrier.Gate.remaining
#print axioms JsProof.Test262.PromiseBarrier.Change
#print axioms JsProof.Test262.PromiseBarrier.Signal
#print axioms JsProof.Test262.PromiseBarrier.Signal.count
#print axioms JsProof.Test262.PromiseBarrier.Gate.signal
#print axioms JsProof.Test262.PromiseBarrier.Gate.next
#print axioms JsProof.Test262.PromiseBarrier.Step
#print axioms JsProof.Test262.PromiseBarrier.repeated
#print axioms JsProof.Test262.PromiseBarrier.Step.eval
#print axioms JsProof.Test262.PromiseBarrier.next_iff
#print axioms JsProof.Test262.PromiseBarrier.Step.unique
#print axioms JsProof.Test262.PromiseBarrier.remaining_zero
#print axioms JsProof.Test262.PromiseBarrier.publish_iff
#print axioms JsProof.Test262.PromiseBarrier.Gate.count_if
#print axioms JsProof.Test262.PromiseBarrier.Step.stable
#print axioms JsProof.Test262.PromiseBarrier.Step.fresh
#print axioms JsProof.Test262.PromiseBarrier.Step.end_loop
#print axioms JsProof.Test262.PromiseBarrier.Step.call
#print axioms JsProof.Test262.PromiseBarrier.Step.publication
#print axioms JsProof.Test262.PromiseBarrier.Step.before_exit
#print axioms JsProof.Test262.PromiseBarrier.Step.after_exit
#print axioms JsProof.Test262.PromiseBarrier.Gate.sent
#print axioms JsProof.Test262.PromiseBarrier.Step.account
#print axioms JsProof.Test262.PromiseBarrier.Tape
#print axioms JsProof.Test262.PromiseBarrier.Tape.record
#print axioms JsProof.Test262.PromiseBarrier.Tracked
#print axioms JsProof.Test262.PromiseBarrier.Tape.advance
#print axioms JsProof.Test262.PromiseBarrier.Tape.advance_iff
#print axioms JsProof.Test262.PromiseBarrier.Tracked.advanced
#print axioms JsProof.Test262.PromiseBarrier.publications
#print axioms JsProof.Test262.PromiseBarrier.Tracked.account
#print axioms JsProof.Test262.PromiseBarrier.Tracked.present
#print axioms JsProof.Test262.PromiseBarrier.Tracked.exact
#print axioms JsProof.Test262.PromiseBarrier.Follows
#print axioms JsProof.Test262.PromiseBarrier.Follows.preserves
#print axioms JsProof.Test262.PromiseBarrier.Follows.repeated
#print axioms JsProof.Test262.PromiseBarrier.Follows.finished
#print axioms JsProof.Test262.PromiseBarrier.Payload
#print axioms JsProof.Test262.PromiseBarrier.Channel
#print axioms JsProof.Test262.PromiseBarrier.Receipt
#print axioms JsProof.Test262.PromiseBarrier.Event
#print axioms JsProof.Test262.PromiseBarrier.World
#print axioms JsProof.Test262.PromiseBarrier.World.log
#print axioms JsProof.Test262.PromiseBarrier.lookup
#print axioms JsProof.Test262.PromiseBarrier.World.get
#print axioms JsProof.Test262.PromiseBarrier.atIndex
#print axioms JsProof.Test262.PromiseBarrier.Dense
#print axioms JsProof.Test262.PromiseBarrier.Payload.values
#print axioms JsProof.Test262.PromiseBarrier.Payload.errors
#print axioms JsProof.Test262.PromiseBarrier.Dense.length
#print axioms JsProof.Test262.PromiseBarrier.World.read
#print axioms JsProof.Test262.PromiseBarrier.ordered
#print axioms JsProof.Test262.PromiseBarrier.World.holds
#print axioms JsProof.Test262.PromiseBarrier.World.verify
#print axioms JsProof.Test262.PromiseBarrier.Verified
#print axioms JsProof.Test262.PromiseBarrier.all_checks
#print axioms JsProof.Test262.PromiseBarrier.verify_iff
#print axioms JsProof.Test262.PromiseBarrier.customBody
#print axioms JsProof.Test262.PromiseBarrier.granted
#print axioms JsProof.Test262.PromiseBarrier.File.payload
#print axioms JsProof.Test262.PromiseBarrier.Change.closing
#print axioms JsProof.Test262.PromiseBarrier.File.channel
#print axioms JsProof.Test262.PromiseBarrier.File.reject
#print axioms JsProof.Test262.PromiseBarrier.File.payment
#print axioms JsProof.Test262.PromiseBarrier.Handler.accept
#print axioms JsProof.Test262.PromiseBarrier.World.credited
#print axioms JsProof.Test262.PromiseBarrier.World.deliver
#print axioms JsProof.Test262.PromiseBarrier.World.prepare
#print axioms JsProof.Test262.PromiseBarrier.World.onSignal
#print axioms JsProof.Test262.PromiseBarrier.Reply
#print axioms JsProof.Test262.PromiseBarrier.File.reply
#print axioms JsProof.Test262.PromiseBarrier.World.trigger
#print axioms JsProof.Test262.PromiseBarrier.World.change
#print axioms JsProof.Test262.PromiseBarrier.World.invoke
#print axioms JsProof.Test262.PromiseBarrier.World.step
#print axioms JsProof.Test262.PromiseBarrier.commands
#print axioms JsProof.Test262.PromiseBarrier.World.adjust
#print axioms JsProof.Test262.PromiseBarrier.World.pull
#print axioms JsProof.Test262.PromiseBarrier.World.exitLoop
#print axioms JsProof.Test262.PromiseBarrier.iterate
#print axioms JsProof.Test262.PromiseBarrier.World.construct
#print axioms JsProof.Test262.PromiseBarrier.File.execute
#print axioms JsProof.Test262.PromiseBarrier.Channel.guarded
#print axioms JsProof.Test262.PromiseBarrier.deposits
#print axioms JsProof.Test262.PromiseBarrier.File.guarded
#print axioms JsProof.Test262.PromiseBarrier.Aligned
#print axioms JsProof.Test262.PromiseBarrier.Aligned.initial
#print axioms JsProof.Test262.PromiseBarrier.Aligned.same
#print axioms JsProof.Test262.PromiseBarrier.Aligned.log
#print axioms JsProof.Test262.PromiseBarrier.Aligned.verify
#print axioms JsProof.Test262.PromiseBarrier.Delivered
#print axioms JsProof.Test262.PromiseBarrier.deliver_iff
#print axioms JsProof.Test262.PromiseBarrier.prepared
#print axioms JsProof.Test262.PromiseBarrier.Aligned.signal
#print axioms JsProof.Test262.PromiseBarrier.Aligned.trigger
#print axioms JsProof.Test262.PromiseBarrier.Aligned.change
#print axioms JsProof.Test262.PromiseBarrier.Aligned.invoke
#print axioms JsProof.Test262.PromiseBarrier.bind_ok
#print axioms JsProof.Test262.PromiseBarrier.Runs
#print axioms JsProof.Test262.PromiseBarrier.Runs.eval
#print axioms JsProof.Test262.PromiseBarrier.commands_iff
#print axioms JsProof.Test262.PromiseBarrier.Loop
#print axioms JsProof.Test262.PromiseBarrier.Loop.eval
#print axioms JsProof.Test262.PromiseBarrier.iterate_iff
#print axioms JsProof.Test262.PromiseBarrier.Aligned.step
#print axioms JsProof.Test262.PromiseBarrier.Runs.aligned
#print axioms JsProof.Test262.PromiseBarrier.Aligned.pull
#print axioms JsProof.Test262.PromiseBarrier.Aligned.exitLoop
#print axioms JsProof.Test262.PromiseBarrier.Loop.aligned
#print axioms JsProof.Test262.PromiseBarrier.Evaluated
#print axioms JsProof.Test262.PromiseBarrier.execute_iff
#print axioms JsProof.Test262.PromiseBarrier.Evaluated.aligned
#print axioms JsProof.Test262.PromiseBarrier.duplicate_call
#print axioms JsProof.Test262.PromiseBarrier.direct_sequence
#print axioms JsProof.Test262.PromiseBarrier.any_exits
#print axioms JsProof.Test262.PromiseBarrier.abrupt_exit
#print axioms JsProof.Test262.PromiseBarrier.File.run
#print axioms JsProof.Test262.PromiseBarrier.File.check
#print axioms JsProof.Test262.PromiseBarrier.File.Execution
#print axioms JsProof.Test262.PromiseBarrier.File.run_iff
#print axioms JsProof.Test262.PromiseBarrier.File.check_iff
#print axioms JsProof.Test262.PromiseBarrier.File.Execution.unique
#print axioms JsProof.Test262.PromiseBarrier.File.Post
#print axioms JsProof.Test262.PromiseBarrier.File.Execution.post
#print axioms JsProof.Test262.PromiseBarrier.Read.Env
#print axioms JsProof.Test262.PromiseBarrier.Read.literal
#print axioms JsProof.Test262.PromiseBarrier.Read.record
#print axioms JsProof.Test262.PromiseBarrier.Read.recordList
#print axioms JsProof.Test262.PromiseBarrier.Read.expectedList
#print axioms JsProof.Test262.PromiseBarrier.Read.arrayRef
#print axioms JsProof.Test262.PromiseBarrier.Read.binding
#print axioms JsProof.Test262.PromiseBarrier.Read.resolve
#print axioms JsProof.Test262.PromiseBarrier.Read.expectedNumber
#print axioms JsProof.Test262.PromiseBarrier.Read.compareRef
#print axioms JsProof.Test262.PromiseBarrier.Read.compareValue
#print axioms JsProof.Test262.PromiseBarrier.Read.check
#print axioms JsProof.Test262.PromiseBarrier.Read.Start
#print axioms JsProof.Test262.PromiseBarrier.Read.arrow
#print axioms JsProof.Test262.PromiseBarrier.Read.raise
#print axioms JsProof.Test262.PromiseBarrier.Read.ret
#print axioms JsProof.Test262.PromiseBarrier.Read.identity
#print axioms JsProof.Test262.PromiseBarrier.Read.constructor
#print axioms JsProof.Test262.PromiseBarrier.Read.thrower
#print axioms JsProof.Test262.PromiseBarrier.Read.supply
#print axioms JsProof.Test262.PromiseBarrier.Read.identityClient
#print axioms JsProof.Test262.PromiseBarrier.Read.abruptClient
#print axioms JsProof.Test262.PromiseBarrier.Read.declarations
#print axioms JsProof.Test262.PromiseBarrier.Read.inlineReject
#print axioms JsProof.Test262.PromiseBarrier.Read.assignment
#print axioms JsProof.Test262.PromiseBarrier.Read.inspect
#print axioms JsProof.Test262.PromiseBarrier.Read.client
#print axioms JsProof.Test262.PromiseBarrier.Read.slotName
#print axioms JsProof.Test262.PromiseBarrier.Read.names
#print axioms JsProof.Test262.PromiseBarrier.Read.bindings
#print axioms JsProof.Test262.PromiseBarrier.Read.invoke
#print axioms JsProof.Test262.PromiseBarrier.Read.command
#print axioms JsProof.Test262.PromiseBarrier.Read.localNames
#print axioms JsProof.Test262.PromiseBarrier.Read.Items
#print axioms JsProof.Test262.PromiseBarrier.Read.item
#print axioms JsProof.Test262.PromiseBarrier.Read.items
#print axioms JsProof.Test262.PromiseBarrier.Read.startChecks
#print axioms JsProof.Test262.PromiseBarrier.Read.bodyOf
#print axioms JsProof.Test262.PromiseBarrier.Read.arguments
#print axioms JsProof.Test262.PromiseBarrier.Read.method
#print axioms JsProof.Test262.PromiseBarrier.Read.allowed
#print axioms JsProof.Test262.PromiseBarrier.Read.after
#print axioms JsProof.Test262.PromiseBarrier.Read.program
#print axioms JsProof.Test262.PromiseBarrier.parse
#print axioms JsProof.Test262.PromiseBarrier.Pass
#print axioms JsProof.Test262.PromiseBarrier.pass
#print axioms JsProof.Test262.PromiseBarrier.Pass.checked
#print axioms JsProof.Test262.PromiseBarrier.Pass.completed
#print axioms JsProof.Test262.PromiseBarrier.Size
#print axioms JsProof.Test262.PromiseBarrier.World.size
#print axioms JsProof.Test262.PromiseBarrier.Size.apply
#print axioms JsProof.Test262.PromiseBarrier.Method.size
#print axioms JsProof.Test262.PromiseBarrier.Delivered.size
#print axioms JsProof.Test262.PromiseBarrier.signal_size
#print axioms JsProof.Test262.PromiseBarrier.Step.size
#print axioms JsProof.Test262.PromiseBarrier.trigger_size
#print axioms JsProof.Test262.PromiseBarrier.change_size
#print axioms JsProof.Test262.PromiseBarrier.invoke_size
#print axioms JsProof.Test262.PromiseBarrier.step_size
#print axioms JsProof.Test262.PromiseBarrier.Runs.size
#print axioms JsProof.Test262.PromiseBarrier.adjust_size
#print axioms JsProof.Test262.PromiseBarrier.pull_size
#print axioms JsProof.Test262.PromiseBarrier.exit_size
#print axioms JsProof.Test262.PromiseBarrier.Loop.size
#print axioms JsProof.Test262.PromiseBarrier.File.Execution.size
#print axioms JsProof.Test262.PromiseBarrier.File.Execution.inputs
#print axioms JsProof.Test262.PromiseBarrier.File.Execution.length
#print axioms JsProof.Test262.PromiseBarrier.Tests.firstValue
#print axioms JsProof.Test262.PromiseBarrier.Tests.wrongFirst
#print axioms JsProof.Test262.PromiseBarrier.Tests.wrongCount
#print axioms JsProof.Test262.PromiseBarrier.Tests.earlyCount
#print axioms JsProof.Test262.PromiseBarrier.Tests.firstUndefined
#print axioms JsProof.Test262.PromiseBarrier.Tests.firstUndefinedExplicit
#print axioms JsProof.Test262.PromiseBarrier.Tests.outOfOrder
#print axioms JsProof.Test262.PromiseBarrier.Tests.wrongSourceOrder
#print axioms JsProof.Test262.PromiseBarrier.Tests.wrongLateValue
#print axioms JsProof.Test262.PromiseBarrier.Tests.premature
#print axioms JsProof.Test262.PromiseBarrier.Tests.neverFilled
#print axioms JsProof.Test262.PromiseBarrier.Tests.sameTwice
#print axioms JsProof.Test262.PromiseBarrier.Tests.earlyRelease
#print axioms JsProof.Test262.PromiseBarrier.Tests.distinctSlotCount
#print axioms JsProof.Test262.PromiseBarrier.Tests.oneGuard
#print axioms JsProof.Test262.PromiseBarrier.Tests.oneGuardReversed
#print axioms JsProof.Test262.PromiseBarrier.Tests.wrongStatus
#print axioms JsProof.Test262.PromiseBarrier.Tests.wrongSettledValue
#print axioms JsProof.Test262.PromiseBarrier.Tests.lateAggregate
#print axioms JsProof.Test262.PromiseBarrier.Tests.syncAggregate
#print axioms JsProof.Test262.PromiseBarrier.Tests.wrongError
#print axioms JsProof.Test262.PromiseBarrier.Tests.position
#print axioms JsProof.Test262.PromiseBarrier.Tests.positionAny
#print axioms JsProof.Test262.PromiseBarrier.Tests.badIdentity
#print axioms JsProof.Test262.PromiseBarrier.Tests.allocatedIdentity
#print axioms JsProof.Test262.PromiseBarrier.Tests.directTwice
#print axioms JsProof.Test262.PromiseBarrier.Tests.directAny
#print axioms JsProof.Test262.PromiseBarrier.Tests.directNotOnce
#print axioms JsProof.Test262.PromiseBarrier.Tests.sequenceCheck
#print axioms JsProof.Test262.PromiseBarrier.Tests.errorIdentity
#print axioms JsProof.Test262.PromiseBarrier.Tests.twiceReject
#print axioms JsProof.Test262.PromiseBarrier.Tests.ignoredOnRejected
#print axioms JsProof.Test262.PromiseBarrier.Tests.missingHelper
#print axioms JsProof.Test262.PromiseBarrier.Tests.unexpectedHelper
#print axioms JsProof.Test262.PromiseBarrier.Tests.sequenceNoBind
#print axioms JsProof.Test262.PromiseBarrier.Tests.noExpected
#print axioms JsProof.Test262.PromiseBarrier.Tests.wrongPair
#print axioms JsProof.Test262.PromiseBarrier.Tests.extraField
#print axioms JsProof.Test262.PromiseBarrier.Tests.wrongKeys
#print axioms JsProof.Test262.PromiseBarrier.Tests.invalidArrow
#print axioms JsProof.Test262.PromiseBarrier.Tests.invalidThrow
#print axioms JsProof.Test262.PromiseBarrier.Tests.invalidCapturedReturn
#print axioms JsProof.Test262.PromiseBarrier.Tests.wrongReturn
#print axioms JsProof.Test262.PromiseBarrier.Tests.misboundInput
#print axioms JsProof.Test262.PromiseBarrier.Tests.shadowedCallback
#print axioms JsProof.Test262.PromiseBarrier.Tests.parameterAlias
#print axioms JsProof.Test262.PromiseBarrier.Tests.aliasCapture
#print axioms JsProof.Test262.PromiseBarrier.Tests.duplicateSlotKey
#print axioms JsProof.Test262.PromiseBarrier.Tests.undeclared
#print axioms JsProof.Test262.PromiseBarrier.Tests.scopeLeak
#print axioms JsProof.Test262.PromiseBarrier.Tests.unboundItem
#print axioms JsProof.Test262.PromiseBarrier.Tests.arrayHoles
#print axioms JsProof.Test262.PromiseBarrier.Tests.spreadItems
#print axioms JsProof.Test262.PromiseBarrier.Tests.missingGet
#print axioms JsProof.Test262.PromiseBarrier.Tests.resolverBreak
#print axioms JsProof.Test262.PromiseBarrier.Tests.nonIdentity
#print axioms JsProof.Test262.PromiseBarrier.Tests.extraStep
#print axioms JsProof.Test262.PromiseBarrier.Tests.noCalls
#print axioms JsProof.Test262.PromiseBarrier.Tests.splitIncrement
#print axioms JsProof.Test262.PromiseBarrier.Tests.extraArgs
#print axioms JsProof.Test262.PromiseBarrier.Tests.wrongCaller
#print axioms JsProof.Test262.PromiseBarrier.Tests.trailingDigits
#print axioms JsProof.Test262.PromiseBarrier.Tests.shadowedRealm
