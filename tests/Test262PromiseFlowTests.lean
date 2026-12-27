import Test262Reflexivity
import Test262PromiseFlow
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.PromiseFlow.Tests

private def verdict (src : String) : String := Id.run do
  let .ok input := lexAll src | return "unsupported"
  let some f := parse input | return "unsupported"
  if f.check then return "passed"
  if f.diagnostic then return "notice"
  return "failed"

private def src_mixed := "function resolve(){throw new Test262Error();}var rejectCallCount=0;function reject(e){rejectCallCount+=1;assert.sameValue(e,'e');}class BadPromise{constructor(executor){executor(resolve,reject);}static resolve(){throw 'e';}}for(var returnMethod of [null,undefined,false,0n,0,true,{},Symbol(),'']){var iterator={[Symbol.iterator](){return this;},next(){return {done:false};},return:returnMethod,};rejectCallCount=0;Promise.race.call(BadPromise,iterator);assert.sameValue(rejectCallCount,1);}"
theorem mixed : verdict src_mixed = "passed" := by kernel_rfl

private def src_numeric := "function resolve(){throw new Test262Error();}var rejectCallCount=0;function reject(e){rejectCallCount+=1;assert.sameValue(e,'e');}class BadPromise{constructor(executor){executor(resolve,reject);}static resolve(){throw 'e';}}for(var returnMethod of [13,0n]){var iterator={[Symbol.iterator](){return this;},next(){return {done:false};},return:returnMethod,};rejectCallCount=0;Promise.race.call(BadPromise,iterator);assert.sameValue(rejectCallCount,1);}"
theorem numeric : verdict src_numeric = "passed" := by kernel_rfl

private def src_maskedWithText := "function resolve(){throw new Test262Error();}var rejectCallCount=0;function reject(e){rejectCallCount+=1;assert.sameValue(e,'z');}class BadPromise{constructor(executor){executor(resolve,reject);}static resolve(){throw 'e';}}for(var returnMethod of [0n]){var iterator={[Symbol.iterator](){return this;},next(){return {done:false};},return:returnMethod,};rejectCallCount=0;Promise.race.call(BadPromise,iterator);assert.sameValue(rejectCallCount,1);}"
theorem maskedWithText : verdict src_maskedWithText = "failed" := by kernel_rfl

private def src_maskedWrongCount := "function resolve(){throw new Test262Error();}var rejectCallCount=0;function reject(e){rejectCallCount+=1;assert.sameValue(e,'e');}class BadPromise{constructor(executor){executor(resolve,reject);}static resolve(){throw 'e';}}for(var returnMethod of [null,undefined]){var iterator={[Symbol.iterator](){return this;},next(){return {done:false};},return:returnMethod,};rejectCallCount=0;Promise.race.call(BadPromise,iterator);assert.sameValue(rejectCallCount,2);}"
theorem maskedWrongCount : verdict src_maskedWrongCount = "failed" := by kernel_rfl

private def src_mixedUnicode := "function resolve(){throw new Test262Error();}var rejectCallCount=0;function reject(e){rejectCallCount+=1;assert.sameValue(e,'\\u0065');}class BadPromise{constructor(executor){executor(resolve,reject);}static resolve(){throw 'e';}}for(var returnMethod of [0]){var iterator={[Symbol.iterator](){return this;},next(){return {done:false};},return:returnMethod,};rejectCallCount=0;Promise.race.call(BadPromise,iterator);assert.sameValue(rejectCallCount,1);}"
theorem mixedUnicode : verdict src_mixedUnicode = "passed" := by kernel_rfl

private def src_wrongInitializer := "function resolve(){throw new Test262Error();}var rejectCallCount=0;function reject(e){rejectCallCount+=1;assert.sameValue(e,'e');}class BadPromise{constructor(executor){executor(resolve,reject);}static resolve(){throw 'e';}}for(var returnMethod of [{}]){var iterator={[Symbol.iterator](){return this;},next(){return {done:false};},return:returnMethod,};rejectCallCount=1;Promise.race.call(BadPromise,iterator);assert.sameValue(rejectCallCount,1);}"
theorem wrongInitializer : verdict src_wrongInitializer = "unsupported" := by kernel_rfl

private def src_shadowed := "var Symbol=function(){};function resolve(){throw new Test262Error();}var rejectCallCount=0;function reject(e){rejectCallCount+=1;assert.sameValue(e,'e');}class BadPromise{constructor(executor){executor(resolve,reject);}static resolve(){throw 'e';}}for(var returnMethod of [Symbol()]){var iterator={[Symbol.iterator](){return this;},next(){return {done:false};},return:returnMethod,};rejectCallCount=0;Promise.race.call(BadPromise,iterator);assert.sameValue(rejectCallCount,1);}"
theorem shadowed : verdict src_shadowed = "unsupported" := by kernel_rfl

private def src_throwASI := "function resolve(){throw new Test262Error();}var rejectCallCount=0;function reject(e){rejectCallCount+=1;assert.sameValue(e,'e');}class BadPromise{constructor(executor){executor(resolve,reject);}static resolve(){throw\n'e';}}for(var returnMethod of [null]){var iterator={[Symbol.iterator](){return this;},next(){return {done:false};},return:returnMethod,};rejectCallCount=0;Promise.race.call(BadPromise,iterator);assert.sameValue(rejectCallCount,1);}"
theorem throwASI : verdict src_throwASI = "unsupported" := by kernel_rfl

private def src_returnASI := "function resolve(){throw new Test262Error();}var rejectCallCount=0;function reject(e){rejectCallCount+=1;assert.sameValue(e,'e');}class BadPromise{constructor(executor){executor(resolve,reject);}static resolve(){throw 'e';}}for(var returnMethod of [true]){var iterator={[Symbol.iterator](){return\nthis;},next(){return {done:false};},return:returnMethod,};rejectCallCount=0;Promise.race.call(BadPromise,iterator);assert.sameValue(rejectCallCount,1);}"
theorem returnASI : verdict src_returnASI = "unsupported" := by kernel_rfl

private def src_tooLong := "function resolve(){throw new Test262Error();}var rejectCallCount=0;function reject(e){rejectCallCount+=1;assert.sameValue(e,'e');}class BadPromise{constructor(executor){executor(resolve,reject);}static resolve(){throw 'e';}}for(var returnMethod of [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]){var iterator={[Symbol.iterator](){return this;},next(){return {done:false};},return:returnMethod,};rejectCallCount=0;Promise.race.call(BadPromise,iterator);assert.sameValue(rejectCallCount,1);}"
theorem tooLong : verdict src_tooLong = "unsupported" := by kernel_rfl

private def src_underscore := "function resolve(){throw new Test262Error();}var rejectCallCount=0;function reject(e){rejectCallCount+=1;assert.sameValue(e,'e');}class BadPromise{constructor(executor){executor(resolve,reject);}static resolve(){throw 'e';}}for(var returnMethod of [0n_]){var iterator={[Symbol.iterator](){return this;},next(){return {done:false};},return:returnMethod,};rejectCallCount=0;Promise.race.call(BadPromise,iterator);assert.sameValue(rejectCallCount,1);}"
theorem underscore : verdict src_underscore = "unsupported" := by kernel_rfl

private def src_ident := "function resolve(){throw new Test262Error();}var rejectCallCount=0;function reject(e){rejectCallCount+=1;assert.sameValue(e,'e');}class BadPromise{constructor(executor){executor(resolve,reject);}static resolve(){throw 'e';}}for(var returnMethod of [0nfoo]){var iterator={[Symbol.iterator](){return this;},next(){return {done:false};},return:returnMethod,};rejectCallCount=0;Promise.race.call(BadPromise,iterator);assert.sameValue(rejectCallCount,1);}"
theorem ident : verdict src_ident = "unsupported" := by kernel_rfl

private def src_suffix := "function resolve(){throw new Test262Error();}var rejectCallCount=0;function reject(e){rejectCallCount+=1;assert.sameValue(e,'e');}class BadPromise{constructor(executor){executor(resolve,reject);}static resolve(){throw 'e';}}for(var returnMethod of [0n4]){var iterator={[Symbol.iterator](){return this;},next(){return {done:false};},return:returnMethod,};rejectCallCount=0;Promise.race.call(BadPromise,iterator);assert.sameValue(rejectCallCount,1);}"
theorem suffix : verdict src_suffix = "unsupported" := by kernel_rfl

private def src_leadingZero := "function resolve(){throw new Test262Error();}var rejectCallCount=0;function reject(e){rejectCallCount+=1;assert.sameValue(e,'e');}class BadPromise{constructor(executor){executor(resolve,reject);}static resolve(){throw 'e';}}for(var returnMethod of [00n]){var iterator={[Symbol.iterator](){return this;},next(){return {done:false};},return:returnMethod,};rejectCallCount=0;Promise.race.call(BadPromise,iterator);assert.sameValue(rejectCallCount,1);}"
theorem leadingZero : verdict src_leadingZero = "unsupported" := by kernel_rfl

private def src_spaced := "function resolve(){throw new Test262Error();}var rejectCallCount=0;function reject(e){rejectCallCount+=1;assert.sameValue(e,'e');}class BadPromise{constructor(executor){executor(resolve,reject);}static resolve(){throw 'e';}}for(var returnMethod of [0 n]){var iterator={[Symbol.iterator](){return this;},next(){return {done:false};},return:returnMethod,};rejectCallCount=0;Promise.race.call(BadPromise,iterator);assert.sameValue(rejectCallCount,1);}"
theorem spaced : verdict src_spaced = "unsupported" := by kernel_rfl

private def src_oneBig := "function resolve(){throw new Test262Error();}var rejectCallCount=0;function reject(e){rejectCallCount+=1;assert.sameValue(e,'e');}class BadPromise{constructor(executor){executor(resolve,reject);}static resolve(){throw 'e';}}for(var returnMethod of [1n]){var iterator={[Symbol.iterator](){return this;},next(){return {done:false};},return:returnMethod,};rejectCallCount=0;Promise.race.call(BadPromise,iterator);assert.sameValue(rejectCallCount,1);}"
theorem oneBig : verdict src_oneBig = "unsupported" := by kernel_rfl

private def src_callable := "function resolve(){throw new Test262Error();}var rejectCallCount=0;function reject(e){rejectCallCount+=1;assert.sameValue(e,'e');}class BadPromise{constructor(executor){executor(resolve,reject);}static resolve(){throw 'e';}}for(var returnMethod of [function(){}]){var iterator={[Symbol.iterator](){return this;},next(){return {done:false};},return:returnMethod,};rejectCallCount=0;Promise.race.call(BadPromise,iterator);assert.sameValue(rejectCallCount,1);}"
theorem callable : verdict src_callable = "unsupported" := by kernel_rfl

private def src_hole := "function resolve(){throw new Test262Error();}var rejectCallCount=0;function reject(e){rejectCallCount+=1;assert.sameValue(e,'e');}class BadPromise{constructor(executor){executor(resolve,reject);}static resolve(){throw 'e';}}for(var returnMethod of [0,,0]){var iterator={[Symbol.iterator](){return this;},next(){return {done:false};},return:returnMethod,};rejectCallCount=0;Promise.race.call(BadPromise,iterator);assert.sameValue(rejectCallCount,1);}"
theorem hole : verdict src_hole = "unsupported" := by kernel_rfl

private def src_emptyLoop := "function resolve(){throw new Test262Error();}var rejectCallCount=0;function reject(e){rejectCallCount+=1;assert.sameValue(e,'e');}class BadPromise{constructor(executor){executor(resolve,reject);}static resolve(){throw 'e';}}for(var returnMethod of []){var iterator={[Symbol.iterator](){return this;},next(){return {done:false};},return:returnMethod,};rejectCallCount=0;Promise.race.call(BadPromise,iterator);assert.sameValue(rejectCallCount,1);}"
theorem emptyLoop : verdict src_emptyLoop = "unsupported" := by kernel_rfl

private def src_reference := "var iterDoneSpy={};var callCount=0;iterDoneSpy[Symbol.iterator]=function(){return {next(){return {value:null,done:false};},return(){callCount+=1;}};};Promise.resolve=function(){throw err;};Promise.any(iterDoneSpy);assert.sameValue(callCount,1);"
theorem reference : verdict src_reference = "notice" := by kernel_rfl

private def src_ordinary := "var iterDoneSpy={};var callCount=0;iterDoneSpy[Symbol.iterator]=function(){return {next(){return {value:null,done:false};},return(){callCount+=1;return {};}};};Promise.resolve=function(){throw new Error();};Promise.any(iterDoneSpy);assert.sameValue(callCount,1);"
theorem ordinary : verdict src_ordinary = "notice" := by kernel_rfl

private def src_test := "var iterDoneSpy={};var callCount=0;iterDoneSpy[Symbol.iterator]=function(){return {next(){return {value:null,done:false};},return(){callCount+=1;}};};Promise.resolve=function(){throw new Test262Error();};Promise.any(iterDoneSpy);assert.sameValue(callCount,1);"
theorem test : verdict src_test = "notice" := by kernel_rfl

private def src_wrongClose := "var iterDoneSpy={};var callCount=0;iterDoneSpy[Symbol.iterator]=function(){return {next(){return {value:null,done:false};},return(){callCount+=1;}};};Promise.resolve=function(){throw err;};Promise.any(iterDoneSpy);assert.sameValue(callCount,0);"
theorem wrongClose : verdict src_wrongClose = "failed" := by kernel_rfl

private def src_unsupportedCleanup := "var iterDoneSpy={};var callCount=0;iterDoneSpy[Symbol.iterator]=function(){return {next(){return {value:null,done:false};},return(){callCount+=1;throw new Error();}};};Promise.resolve=function(){throw err;};Promise.any(iterDoneSpy);assert.sameValue(callCount,1);"
theorem unsupportedCleanup : verdict src_unsupportedCleanup = "unsupported" := by kernel_rfl

private def src_shadowReference := "var err=0;var iterDoneSpy={};var callCount=0;iterDoneSpy[Symbol.iterator]=function(){return {next(){return {value:null,done:false};},return(){callCount+=1;}};};Promise.resolve=function(){throw err;};Promise.any(iterDoneSpy);assert.sameValue(callCount,1);"
theorem shadowReference : verdict src_shadowReference = "unsupported" := by kernel_rfl

private def src_extra := "var iterDoneSpy={};var callCount=0;iterDoneSpy[Symbol.iterator]=function(){return {next(){return {value:null,done:false};},return(){callCount+=1;}};};Promise.resolve=function(){throw err;};Promise.any(iterDoneSpy);assert.sameValue(callCount,1);void 0;"
theorem extra : verdict src_extra = "unsupported" := by kernel_rfl

private def src_noTests := "var iterDoneSpy={};var callCount=0;iterDoneSpy[Symbol.iterator]=function(){return {next(){return {value:null,done:false};},return(){callCount+=1;}};};Promise.resolve=function(){throw err;};Promise.any(iterDoneSpy);"
theorem noTests : verdict src_noTests = "unsupported" := by kernel_rfl

private def src_badKey := "var iterDoneSpy={};var callCount=0;iterDoneSpy[Symbol.iterator]=function(){return {next(){return {value:null,done:false};},return(){callCount+=1;}};};Promise.resolve=function(){throw err;};Promise.any(iterDoneSpy);assert.sameValue(getCount,1);"
theorem badKey : verdict src_badKey = "unsupported" := by kernel_rfl

private def src_badMessage := "var iterDoneSpy={};var callCount=0;iterDoneSpy[Symbol.iterator]=function(){return {next(){return {value:null,done:false};},return(){callCount+=1;}};};Promise.resolve=function(){throw err;};Promise.any(iterDoneSpy);assert.sameValue(callCount,1,err);"
theorem badMessage : verdict src_badMessage = "unsupported" := by kernel_rfl

private def src_exhausted := "var nextCount=0;var returnCount=0;var iter={};iter[Symbol.iterator]=function(){return {next(){nextCount+=1;return {done:true};},return(){returnCount+=1;return {};}};};var P=function(executor){return new Promise(function(_,reject){executor(function(){throw new Test262Error();},reject);});};P.resolve=Promise.resolve;Promise.allSettled.call(P,iter);assert.sameValue(nextCount,1);assert.sameValue(returnCount,0);"
theorem exhausted : verdict src_exhausted = "notice" := by kernel_rfl

private def src_exhaustedNoClose := "var nextCount=0;var returnCount=0;var iter={};iter[Symbol.iterator]=function(){return {next(){nextCount+=1;return {done:true};},return(){returnCount+=1;return {};}};};var P=function(executor){return new Promise(function(_,reject){executor(function(){throw new Test262Error();},reject);});};P.resolve=Promise.resolve;Promise.allSettled.call(P,iter);assert.sameValue(nextCount,1);assert.sameValue(returnCount,1);"
theorem exhaustedNoClose : verdict src_exhaustedNoClose = "failed" := by kernel_rfl

private def src_invalidRace := "var nextCount=0;var returnCount=0;var iter={};iter[Symbol.iterator]=function(){return {next(){nextCount+=1;return {done:true};},return(){returnCount+=1;return {};}};};var P=function(executor){return new Promise(function(_,reject){executor(function(){throw new Test262Error();},reject);});};P.resolve=Promise.resolve;Promise.race.call(P,iter);assert.sameValue(nextCount,1);assert.sameValue(returnCount,0);"
theorem invalidRace : verdict src_invalidRace = "unsupported" := by kernel_rfl

private def src_thenRead := "var promise=new Promise(function(){});var iter={};var returnCount=0;iter[Symbol.iterator]=function(){return {next(){return {done:false,value:promise};},return(){returnCount+=1;return {};}};};Object.defineProperty(promise,'then',{get:function(){throw new Test262Error();}});Promise.race(iter);assert.sameValue(returnCount,1);"
theorem thenRead : verdict src_thenRead = "notice" := by kernel_rfl

private def src_thenCall := "var promise=new Promise(function(){});var iter={};var returnCount=0;iter[Symbol.iterator]=function(){return {next(){return {done:false,value:promise};},return(){returnCount+=1;return {};}};};Object.defineProperty(promise,'then',{value:function(){throw new Test262Error();}});Promise.race(iter);assert.sameValue(returnCount,1);"
theorem thenCall : verdict src_thenCall = "notice" := by kernel_rfl

private def src_thenCount := "var promise=new Promise(function(){});var iter={};var returnCount=0;iter[Symbol.iterator]=function(){return {next(){return {done:false,value:promise};},return(){returnCount+=1;return {};}};};Object.defineProperty(promise,'then',{value:function(){throw new Test262Error();}});Promise.race(iter);assert.sameValue(returnCount,0);"
theorem thenCount : verdict src_thenCount = "failed" := by kernel_rfl

private def src_thenSet := "var promise=new Promise(function(){});var iter={};var returnCount=0;iter[Symbol.iterator]=function(){return {next(){return {done:false,value:promise};},return(){returnCount+=1;return {};}};};Object.defineProperty(promise,'then',{set:function(){throw new Test262Error();}});Promise.race(iter);assert.sameValue(returnCount,1);"
theorem thenSet : verdict src_thenSet = "unsupported" := by kernel_rfl

private def src_doneBeforeValue := "var iterStepThrows={};var poisonedDone={};var returnCount=0;var error=new Test262Error();Object.defineProperty(poisonedDone,'done',{get(){throw error;}});Object.defineProperty(poisonedDone,'value',{get(){}});iterStepThrows[Symbol.iterator]=function(){return {next(){return poisonedDone;},return(){returnCount+=1;return {};}};};Promise.all(iterStepThrows);assert.sameValue(returnCount,0);"
theorem doneBeforeValue : verdict src_doneBeforeValue = "notice" := by kernel_rfl

private def src_valueFailure := "var iterNextValThrows={};var returnCount=0;var poisonedVal={done:false};var error=new Test262Error();Object.defineProperty(poisonedVal,'value',{get(){throw error;}});iterNextValThrows[Symbol.iterator]=function(){return {next(){return poisonedVal;},return(){returnCount+=1;return {};}};};Promise.all(iterNextValThrows);assert.sameValue(returnCount,0);"
theorem valueFailure : verdict src_valueFailure = "notice" := by kernel_rfl

private def src_noCloseDone := "var iterStepThrows={};var poisonedDone={};var returnCount=0;var error=new Test262Error();Object.defineProperty(poisonedDone,'done',{get(){throw error;}});Object.defineProperty(poisonedDone,'value',{get(){}});iterStepThrows[Symbol.iterator]=function(){return {next(){return poisonedDone;},return(){returnCount+=1;return {};}};};Promise.all(iterStepThrows);assert.sameValue(returnCount,1);"
theorem noCloseDone : verdict src_noCloseDone = "failed" := by kernel_rfl

private def src_noCloseValue := "var iterNextValThrows={};var returnCount=0;var poisonedVal={done:false};var error=new Test262Error();Object.defineProperty(poisonedVal,'value',{get(){throw error;}});iterNextValThrows[Symbol.iterator]=function(){return {next(){return poisonedVal;},return(){returnCount+=1;return {};}};};Promise.all(iterNextValThrows);assert.sameValue(returnCount,1);"
theorem noCloseValue : verdict src_noCloseValue = "failed" := by kernel_rfl

private def src_emptyRace := "var resolve=Promise.resolve;var getCount=0;var callCount=0;Object.defineProperty(Promise,'resolve',{configurable:true,get(){getCount+=1;return function(){callCount+=1;return resolve.apply(Promise,arguments);};}});Promise.race([]);assert.sameValue(getCount,1);assert.sameValue(callCount,0);"
theorem emptyRace : verdict src_emptyRace = "passed" := by kernel_rfl

private def src_emptyAny := "var resolve=Promise.resolve;var getCount=0;var callCount=0;Object.defineProperty(Promise,'resolve',{configurable:true,get(){getCount+=1;return function(){callCount+=1;return resolve.apply(Promise,arguments);};}});Promise.any([]);assert.sameValue(getCount,1);assert.sameValue(callCount,0);"
theorem emptyAny : verdict src_emptyAny = "notice" := by kernel_rfl

private def src_someWin := "var p1=Promise.reject(1);var p2=Promise.reject(2);var p3=Promise.resolve(3);var p4=Promise.resolve(4);var resolve=Promise.resolve;var getCount=0;var callCount=0;Object.defineProperty(Promise,'resolve',{configurable:true,get(){getCount+=1;return function(){callCount+=1;return resolve.apply(Promise,arguments);};}});Promise.any([p1,p2,p3,p4]);assert.sameValue(getCount,1);assert.sameValue(callCount,4);"
theorem someWin : verdict src_someWin = "passed" := by kernel_rfl

private def src_firstWin := "var p1=Promise.resolve(1);var p2=Promise.reject(2);var p3=Promise.resolve(3);var p4=Promise.resolve(4);var resolve=Promise.resolve;var getCount=0;var callCount=0;Object.defineProperty(Promise,'resolve',{configurable:true,get(){getCount+=1;return function(){callCount+=1;return resolve.apply(Promise,arguments);};}});Promise.race([p1,p2,p3,p4]);assert.sameValue(getCount,1);assert.sameValue(callCount,4);"
theorem firstWin : verdict src_firstWin = "passed" := by kernel_rfl

private def src_firstLose := "var p1=Promise.reject(1);var p2=Promise.resolve(2);var p3=Promise.resolve(3);var p4=Promise.resolve(4);var resolve=Promise.resolve;var getCount=0;var callCount=0;Object.defineProperty(Promise,'resolve',{configurable:true,get(){getCount+=1;return function(){callCount+=1;return resolve.apply(Promise,arguments);};}});Promise.race([p1,p2,p3,p4]);assert.sameValue(getCount,1);assert.sameValue(callCount,4);"
theorem firstLose : verdict src_firstLose = "notice" := by kernel_rfl

private def src_allRejected := "var p1=Promise.reject(1);var p2=Promise.reject(2);var p3=Promise.reject(3);var p4=Promise.reject(4);var resolve=Promise.resolve;var getCount=0;var callCount=0;Object.defineProperty(Promise,'resolve',{configurable:true,get(){getCount+=1;return function(){callCount+=1;return resolve.apply(Promise,arguments);};}});Promise.any([p1,p2,p3,p4]);assert.sameValue(getCount,1);assert.sameValue(callCount,4);"
theorem allRejected : verdict src_allRejected = "notice" := by kernel_rfl

private def src_allComplete := "var p1=Promise.resolve(1);var p2=Promise.resolve(2);var p3=Promise.resolve(3);var p4=Promise.resolve(4);var resolve=Promise.resolve;var getCount=0;var callCount=0;Object.defineProperty(Promise,'resolve',{configurable:true,get(){getCount+=1;return function(){callCount+=1;return resolve.apply(Promise,arguments);};}});Promise.all([p1,p2,p3,p4]);assert.sameValue(getCount,1);assert.sameValue(callCount,4);"
theorem allComplete : verdict src_allComplete = "passed" := by kernel_rfl

private def src_rejectEarly := "var p1=Promise.reject(1);var p2=Promise.resolve(2);var p3=Promise.resolve(3);var p4=Promise.resolve(4);var resolve=Promise.resolve;var getCount=0;var callCount=0;Object.defineProperty(Promise,'resolve',{configurable:true,get(){getCount+=1;return function(){callCount+=1;return resolve.apply(Promise,arguments);};}});Promise.all([p1,p2,p3,p4]);assert.sameValue(getCount,1);assert.sameValue(callCount,4);"
theorem rejectEarly : verdict src_rejectEarly = "notice" := by kernel_rfl

private def src_reasons := "var p1=Promise.reject(1);var p2=Promise.reject(2);var p3=Promise.reject(3);var p4=Promise.reject(4);var resolve=Promise.resolve;var getCount=0;var callCount=0;Object.defineProperty(Promise,'resolve',{configurable:true,get(){getCount+=1;return function(){callCount+=1;return resolve.apply(Promise,arguments);};}});Promise.allSettled([p1,p2,p3,p4]);assert.sameValue(getCount,1);assert.sameValue(callCount,4);"
theorem reasons : verdict src_reasons = "passed" := by kernel_rfl

private def src_cachedRead := "var p1=Promise.resolve(1);var p2=Promise.resolve(2);var p3=Promise.resolve(3);var p4=Promise.resolve(4);var resolve=Promise.resolve;var getCount=0;var callCount=0;Object.defineProperty(Promise,'resolve',{configurable:true,get(){getCount+=1;return function(){callCount+=1;return resolve.apply(Promise,arguments);};}});Promise.all([p1,p2,p3,p4]);assert.sameValue(getCount,4);assert.sameValue(callCount,4);"
theorem cachedRead : verdict src_cachedRead = "failed" := by kernel_rfl

private def src_fourCalls := "var p1=Promise.resolve(1);var p2=Promise.resolve(2);var p3=Promise.resolve(3);var p4=Promise.resolve(4);var resolve=Promise.resolve;var getCount=0;var callCount=0;Object.defineProperty(Promise,'resolve',{configurable:true,get(){getCount+=1;return function(){callCount+=1;return resolve.apply(Promise,arguments);};}});Promise.race([p1,p2,p3,p4]);assert.sameValue(getCount,1);assert.sameValue(callCount,1);"
theorem fourCalls : verdict src_fourCalls = "failed" := by kernel_rfl

private def src_emptyAccessor := "var resolve=Promise.resolve;var getCount=0;var callCount=0;Object.defineProperty(Promise,'resolve',{configurable:true,get(){getCount+=1;return function(){callCount+=1;return resolve.apply(Promise,arguments);};}});Promise.race([]);assert.sameValue(getCount,0);assert.sameValue(callCount,0);"
theorem emptyAccessor : verdict src_emptyAccessor = "failed" := by kernel_rfl

private def src_badReceiver := "var resolve=Promise.resolve;var getCount=0;var callCount=0;Object.defineProperty(Promise,'resolve',{configurable:true,get(){getCount+=1;return function(){callCount+=1;return resolve.apply(Object,arguments);};}});Promise.race([]);assert.sameValue(getCount,1);assert.sameValue(callCount,0);"
theorem badReceiver : verdict src_badReceiver = "unsupported" := by kernel_rfl

private def src_noForward := "var resolve=Promise.resolve;var getCount=0;var callCount=0;Object.defineProperty(Promise,'resolve',{configurable:true,get(){getCount+=1;return function(){callCount+=1;resolve.apply(Promise,arguments);};}});Promise.all([]);assert.sameValue(getCount,1);assert.sameValue(callCount,0);"
theorem noForward : verdict src_noForward = "unsupported" := by kernel_rfl

private def src_argumentSequence := "var p1=new Promise(function(){});var p2=new Promise(function(){});var p3=new Promise(function(){});var resolve=Promise.resolve;var callCount=0;var current=p1;var next=p2;var afterNext=p3;Promise.resolve=function(nextValue){assert.sameValue(nextValue,current);assert.sameValue(arguments.length,1);assert.sameValue(this,Promise);current=next;next=afterNext;afterNext=null;callCount+=1;return resolve.apply(Promise,arguments);};Promise.all([p1,p2,p3]);assert.sameValue(callCount,3);"
theorem argumentSequence : verdict src_argumentSequence = "passed" := by kernel_rfl

private def src_receiverSequence := "var p1=new Promise(function(){});var p2=new Promise(function(){});var p3=new Promise(function(){});var callCount=0;var currentThis=p1;var nextThis=p2;var afterNextThis=p3;p1.then=p2.then=p3.then=function(a,b){assert.sameValue(typeof a,'function');assert.sameValue(a.length,1);assert.sameValue(typeof b,'function');assert.sameValue(b.length,1);assert.sameValue(arguments.length,2);assert.sameValue(this,currentThis);currentThis=nextThis;nextThis=afterNextThis;afterNextThis=null;callCount+=1;};Promise.all([p1,p2,p3]);assert.sameValue(callCount,3);"
theorem receiverSequence : verdict src_receiverSequence = "passed" := by kernel_rfl

private def src_wrongSequence := "var p1=new Promise(function(){});var p2=new Promise(function(){});var p3=new Promise(function(){});var resolve=Promise.resolve;var callCount=0;var current=p1;var next=p2;var afterNext=p3;Promise.resolve=function(nextValue){assert.sameValue(nextValue,current);assert.sameValue(arguments.length,1);assert.sameValue(this,Promise);current=next;next=afterNext;afterNext=null;callCount+=1;return resolve.apply(Promise,arguments);};Promise.all([p2,p1,p3]);assert.sameValue(callCount,3);"
theorem wrongSequence : verdict src_wrongSequence = "failed" := by kernel_rfl

private def src_wrongThis := "var p1=new Promise(function(){});var p2=new Promise(function(){});var p3=new Promise(function(){});var callCount=0;var currentThis=p1;var nextThis=p2;var afterNextThis=p3;p1.then=p2.then=p3.then=function(a,b){assert.sameValue(typeof a,'function');assert.sameValue(a.length,1);assert.sameValue(typeof b,'function');assert.sameValue(b.length,1);assert.sameValue(arguments.length,2);assert.sameValue(this,currentThis);currentThis=nextThis;nextThis=afterNextThis;afterNextThis=null;callCount+=1;};Promise.all([p1,p3,p2]);assert.sameValue(callCount,3);"
theorem wrongThis : verdict src_wrongThis = "failed" := by kernel_rfl

private def src_wrongKind := "var p1=new Promise(function(){});var p2=new Promise(function(){});var p3=new Promise(function(){});var callCount=0;var currentThis=p1;var nextThis=p2;var afterNextThis=p3;p1.then=p2.then=p3.then=function(a,b){assert.sameValue(typeof a,'string');assert.sameValue(a.length,1);assert.sameValue(typeof b,'function');assert.sameValue(b.length,1);assert.sameValue(arguments.length,2);assert.sameValue(this,currentThis);currentThis=nextThis;nextThis=afterNextThis;afterNextThis=null;callCount+=1;};Promise.all([p1,p2,p3]);assert.sameValue(callCount,3);"
theorem wrongKind : verdict src_wrongKind = "failed" := by kernel_rfl

private def src_wrongArity := "var p1=new Promise(function(){});var p2=new Promise(function(){});var p3=new Promise(function(){});var callCount=0;var currentThis=p1;var nextThis=p2;var afterNextThis=p3;p1.then=p2.then=p3.then=function(a,b){assert.sameValue(typeof a,'function');assert.sameValue(a.length,1);assert.sameValue(typeof b,'function');assert.sameValue(b.length,0);assert.sameValue(arguments.length,2);assert.sameValue(this,currentThis);currentThis=nextThis;nextThis=afterNextThis;afterNextThis=null;callCount+=1;};Promise.all([p1,p2,p3]);assert.sameValue(callCount,3);"
theorem wrongArity : verdict src_wrongArity = "failed" := by kernel_rfl

private def src_wrongCount := "var p1=new Promise(function(){});var p2=new Promise(function(){});var p3=new Promise(function(){});var resolve=Promise.resolve;var callCount=0;var current=p1;var next=p2;var afterNext=p3;Promise.resolve=function(nextValue){assert.sameValue(nextValue,current);assert.sameValue(arguments.length,2);assert.sameValue(this,Promise);current=next;next=afterNext;afterNext=null;callCount+=1;return resolve.apply(Promise,arguments);};Promise.all([p1,p2,p3]);assert.sameValue(callCount,3);"
theorem wrongCount : verdict src_wrongCount = "failed" := by kernel_rfl

private def src_wrongShift := "var p1=new Promise(function(){});var p2=new Promise(function(){});var p3=new Promise(function(){});var callCount=0;var currentThis=p1;var nextThis=p2;var afterNextThis=p3;p1.then=p2.then=p3.then=function(a,b){assert.sameValue(typeof a,'function');assert.sameValue(a.length,1);assert.sameValue(typeof b,'function');assert.sameValue(b.length,1);assert.sameValue(arguments.length,2);assert.sameValue(this,currentThis);currentThis=afterNextThis;nextThis=afterNextThis;afterNextThis=null;callCount+=1;};Promise.all([p1,p2,p3]);assert.sameValue(callCount,3);"
theorem wrongShift : verdict src_wrongShift = "unsupported" := by kernel_rfl

private def src_oldReference := "let originalCallCount=0;let newCallCount=0;let P=function(executor){executor(()=>{},()=>{});};P.resolve=function(){return originalThenable;};let originalThenable={then(){originalCallCount+=1;}};let newThenable={then(){newCallCount+=1;}};Promise.any.call(P,[originalThenable]);assert.sameValue(newCallCount,0);assert.sameValue(originalCallCount,1);"
theorem oldReference : verdict src_oldReference = "passed" := by kernel_rfl

private def src_otherObject := "let originalCallCount=0;let newCallCount=0;let P=function(executor){executor(()=>{},()=>{});};P.resolve=function(){return newThenable;};let originalThenable={then(){originalCallCount+=1;}};let newThenable={then(){newCallCount+=1;}};Promise.any.call(P,[originalThenable]);assert.sameValue(newCallCount,0);assert.sameValue(originalCallCount,1);"
theorem otherObject : verdict src_otherObject = "failed" := by kernel_rfl

private def src_newReference := "let originalCallCount=0;let newCallCount=0;let P=function(executor){executor(()=>{},()=>{});};P.resolve=function(){return newThenable;};let originalThenable={then(){originalCallCount+=1;}};let newThenable={then(){newCallCount+=1;}};Promise.any.call(P,[originalThenable]);assert.sameValue(newCallCount,1);assert.sameValue(originalCallCount,0);"
theorem newReference : verdict src_newReference = "passed" := by kernel_rfl

private def src_badArrow := "let originalCallCount=0;let newCallCount=0;let P=function(executor){executor(()\n=>{},()=>{});};P.resolve=function(){return originalThenable;};let originalThenable={then(){originalCallCount+=1;}};let newThenable={then(){newCallCount+=1;}};Promise.any.call(P,[originalThenable]);assert.sameValue(newCallCount,0);assert.sameValue(originalCallCount,1);"
theorem badArrow : verdict src_badArrow = "unsupported" := by kernel_rfl

private def src_species := "function C(executor){executor(()=>{},()=>{});}C.resolve=function(){};Object.defineProperty(C,Symbol.species,{get(){throw new Test262Error();}});Promise.race.call(C,[1]);"
theorem species : verdict src_species = "passed" := by kernel_rfl

private def src_speciesEmpty := "function C(executor){executor(()=>{},()=>{});}C.resolve=function(){};Object.defineProperty(C,Symbol.species,{get(){throw new Test262Error();}});Promise.race.call(C,[]);"
theorem speciesEmpty : verdict src_speciesEmpty = "passed" := by kernel_rfl

private def src_wrongProperty := "function C(executor){executor(()=>{},()=>{});}C.resolve=function(){};Object.defineProperty(C,Symbol.iterator,{get(){throw new Test262Error();}});Promise.race.call(C,[1]);"
theorem wrongProperty : verdict src_wrongProperty = "unsupported" := by kernel_rfl

private def src_unavailable := "function C(executor){executor(()=>{},()=>{});}C.resolve=function(){};Object.defineProperty(C,Symbol.species,{get(){throw new Test262Error();}});Promise.allKeyed.call(C,[1]);"
theorem unavailable : verdict src_unavailable = "unsupported" := by kernel_rfl

end JsProof.Test262.PromiseFlow.Tests

#print axioms JsProof.Test262.PromiseFlow.Comb
#print axioms JsProof.Test262.PromiseFlow.Tokens
#print axioms JsProof.Test262.PromiseFlow.Reader
#print axioms JsProof.Test262.PromiseFlow.Counter
#print axioms JsProof.Test262.PromiseFlow.Cause
#print axioms JsProof.Test262.PromiseFlow.Cause.value
#print axioms JsProof.Test262.PromiseFlow.Cause.ofValue
#print axioms JsProof.Test262.PromiseFlow.Cause.injective
#print axioms JsProof.Test262.PromiseFlow.Invalid
#print axioms JsProof.Test262.PromiseFlow.Cleanup
#print axioms JsProof.Test262.PromiseFlow.Stage
#print axioms JsProof.Test262.PromiseFlow.Stop
#print axioms JsProof.Test262.PromiseFlow.Seed
#print axioms JsProof.Test262.PromiseFlow.Probe
#print axioms JsProof.Test262.PromiseFlow.Input
#print axioms JsProof.Test262.PromiseFlow.Test
#print axioms JsProof.Test262.PromiseFlow.File
#print axioms JsProof.Test262.PromiseFlow.Event
#print axioms JsProof.Test262.PromiseFlow.Trace
#print axioms JsProof.Test262.PromiseFlow.Report
#print axioms JsProof.Test262.PromiseFlow.writes
#print axioms JsProof.Test262.PromiseFlow.rejectedText
#print axioms JsProof.Test262.PromiseFlow.species
#print axioms JsProof.Test262.PromiseFlow.Test.holds
#print axioms JsProof.Test262.PromiseFlow.effective
#print axioms JsProof.Test262.PromiseFlow.Completion
#print axioms JsProof.Test262.PromiseFlow.Inner
#print axioms JsProof.Test262.PromiseFlow.Cleanup.inner
#print axioms JsProof.Test262.PromiseFlow.Inner.finish
#print axioms JsProof.Test262.PromiseFlow.close
#print axioms JsProof.Test262.PromiseFlow.no_close
#print axioms JsProof.Test262.PromiseFlow.preserve_throw
#print axioms JsProof.Test262.PromiseFlow.non_callable
#print axioms JsProof.Test262.PromiseFlow.primitive_return
#print axioms JsProof.Test262.PromiseFlow.cleanup_effect
#print axioms JsProof.Test262.PromiseFlow.nullish
#print axioms JsProof.Test262.PromiseFlow.empty_close_iff
#print axioms JsProof.Test262.PromiseFlow.writes_append
#print axioms JsProof.Test262.PromiseFlow.close_writes
#print axioms JsProof.Test262.PromiseFlow.operand
#print axioms JsProof.Test262.PromiseFlow.Stage.first
#print axioms JsProof.Test262.PromiseFlow.fieldTrace
#print axioms JsProof.Test262.PromiseFlow.Attempt
#print axioms JsProof.Test262.PromiseFlow.Stage.attempt
#print axioms JsProof.Test262.PromiseFlow.Stage.live
#print axioms JsProof.Test262.PromiseFlow.Stage.done_bit
#print axioms JsProof.Test262.PromiseFlow.done_short_circuit
#print axioms JsProof.Test262.PromiseFlow.exhausted_capability
#print axioms JsProof.Test262.PromiseFlow.then_read_precedence
#print axioms JsProof.Test262.PromiseFlow.Stage.custom
#print axioms JsProof.Test262.PromiseFlow.Stage.reserve
#print axioms JsProof.Test262.PromiseFlow.Stage.allocated
#print axioms JsProof.Test262.PromiseFlow.Stop.recover
#print axioms JsProof.Test262.PromiseFlow.Stop.preserved
#print axioms JsProof.Test262.PromiseFlow.Stop.closes_iff
#print axioms JsProof.Test262.PromiseFlow.Stop.before
#print axioms JsProof.Test262.PromiseFlow.Stop.run
#print axioms JsProof.Test262.PromiseFlow.Stop.normal_form
#print axioms JsProof.Test262.PromiseFlow.reserve
#print axioms JsProof.Test262.PromiseFlow.allocate
#print axioms JsProof.Test262.PromiseFlow.allocateAll
#print axioms JsProof.Test262.PromiseFlow.allocate_length
#print axioms JsProof.Test262.PromiseFlow.hook
#print axioms JsProof.Test262.PromiseFlow.context
#print axioms JsProof.Test262.PromiseFlow.register
#print axioms JsProof.Test262.PromiseFlow.Sent
#print axioms JsProof.Test262.PromiseFlow.register_iff
#print axioms JsProof.Test262.PromiseFlow.Sent.counts
#print axioms JsProof.Test262.PromiseFlow.Sent.reuses
#print axioms JsProof.Test262.PromiseFlow.startTrace
#print axioms JsProof.Test262.PromiseFlow.visits
#print axioms JsProof.Test262.PromiseFlow.visits_writes
#print axioms JsProof.Test262.PromiseFlow.visit_counts
#print axioms JsProof.Test262.PromiseFlow.runner
#print axioms JsProof.Test262.PromiseFlow.phases
#print axioms JsProof.Test262.PromiseFlow.beginDrain
#print axioms JsProof.Test262.PromiseFlow.reportFor
#print axioms JsProof.Test262.PromiseFlow.getterRun
#print axioms JsProof.Test262.PromiseFlow.Queued
#print axioms JsProof.Test262.PromiseFlow.getter_iff
#print axioms JsProof.Test262.PromiseFlow.Queued.counts
#print axioms JsProof.Test262.PromiseFlow.Queued.no_listener
#print axioms JsProof.Test262.PromiseFlow.typeName
#print axioms JsProof.Test262.PromiseFlow.resolving
#print axioms JsProof.Test262.PromiseFlow.invokeFrame
#print axioms JsProof.Test262.PromiseFlow.Probe.tests
#print axioms JsProof.Test262.PromiseFlow.Probe.thenProbe
#print axioms JsProof.Test262.PromiseFlow.Probe.current
#print axioms JsProof.Test262.PromiseFlow.Probe.current_iff
#print axioms JsProof.Test262.PromiseFlow.Probe.inOrder
#print axioms JsProof.Test262.PromiseFlow.accepted_append
#print axioms JsProof.Test262.PromiseFlow.Probe.receivers
#print axioms JsProof.Test262.PromiseFlow.pending
#print axioms JsProof.Test262.PromiseFlow.orderedLedger
#print axioms JsProof.Test262.PromiseFlow.orderedRun
#print axioms JsProof.Test262.PromiseFlow.order_receivers
#print axioms JsProof.Test262.PromiseFlow.order_override
#print axioms JsProof.Test262.PromiseFlow.capability
#print axioms JsProof.Test262.PromiseFlow.provided
#print axioms JsProof.Test262.PromiseFlow.Resolver
#print axioms JsProof.Test262.PromiseFlow.Property
#print axioms JsProof.Test262.PromiseFlow.access
#print axioms JsProof.Test262.PromiseFlow.Output
#print axioms JsProof.Test262.PromiseFlow.Resolver.call
#print axioms JsProof.Test262.PromiseFlow.empty
#print axioms JsProof.Test262.PromiseFlow.rejectOpen
#print axioms JsProof.Test262.PromiseFlow.single
#print axioms JsProof.Test262.PromiseFlow.consume
#print axioms JsProof.Test262.PromiseFlow.poisoned
#print axioms JsProof.Test262.PromiseFlow.never_species
#print axioms JsProof.Test262.PromiseFlow.selection
#print axioms JsProof.Test262.PromiseFlow.poisoned_any
#print axioms JsProof.Test262.PromiseFlow.custom_close
#print axioms JsProof.Test262.PromiseFlow.Input.run
#print axioms JsProof.Test262.PromiseFlow.Trial
#print axioms JsProof.Test262.PromiseFlow.trial_iff
#print axioms JsProof.Test262.PromiseFlow.Report.checked
#print axioms JsProof.Test262.PromiseFlow.Valid
#print axioms JsProof.Test262.PromiseFlow.every_iff
#print axioms JsProof.Test262.PromiseFlow.checked_iff
#print axioms JsProof.Test262.PromiseFlow.runList
#print axioms JsProof.Test262.PromiseFlow.Trials
#print axioms JsProof.Test262.PromiseFlow.Trials.run
#print axioms JsProof.Test262.PromiseFlow.runList_iff
#print axioms JsProof.Test262.PromiseFlow.File.run
#print axioms JsProof.Test262.PromiseFlow.File.Execution
#print axioms JsProof.Test262.PromiseFlow.File.run_iff
#print axioms JsProof.Test262.PromiseFlow.File.Execution.unique
#print axioms JsProof.Test262.PromiseFlow.Report.clean
#print axioms JsProof.Test262.PromiseFlow.File.check
#print axioms JsProof.Test262.PromiseFlow.File.Success
#print axioms JsProof.Test262.PromiseFlow.File.check_iff
#print axioms JsProof.Test262.PromiseFlow.Report.notice
#print axioms JsProof.Test262.PromiseFlow.File.diagnostic
#print axioms JsProof.Test262.PromiseFlow.Stop.notice
#print axioms JsProof.Test262.PromiseFlow.passive
#print axioms JsProof.Test262.PromiseFlow.masked
#print axioms JsProof.Test262.PromiseFlow.Stop.called
#print axioms JsProof.Test262.PromiseFlow.Trials.length
#print axioms JsProof.Test262.PromiseFlow.Trials.covered
#print axioms JsProof.Test262.PromiseFlow.Trials.complete
#print axioms JsProof.Test262.PromiseFlow.File.Post
#print axioms JsProof.Test262.PromiseFlow.File.Success.post
#print axioms JsProof.Test262.PromiseFlow.Report.notice_iff
#print axioms JsProof.Test262.PromiseFlow.File.diagnostic_reason
#print axioms JsProof.Test262.PromiseFlow.File.separate
#print axioms JsProof.Test262.PromiseFlow.extra
#print axioms JsProof.Test262.PromiseFlow.scan
#print axioms JsProof.Test262.PromiseFlow.lexAll
#print axioms JsProof.Test262.PromiseFlow.Scanned
#print axioms JsProof.Test262.PromiseFlow.scan_sound
#print axioms JsProof.Test262.PromiseFlow.suffix_blocked
#print axioms JsProof.Test262.PromiseFlow.Read.text
#print axioms JsProof.Test262.PromiseFlow.Read.ret
#print axioms JsProof.Test262.PromiseFlow.Read.raising
#print axioms JsProof.Test262.PromiseFlow.Read.form
#print axioms JsProof.Test262.PromiseFlow.Read.methodName
#print axioms JsProof.Test262.PromiseFlow.Read.method
#print axioms JsProof.Test262.PromiseFlow.Read.key
#print axioms JsProof.Test262.PromiseFlow.Read.countDecl
#print axioms JsProof.Test262.PromiseFlow.Read.increment
#print axioms JsProof.Test262.PromiseFlow.Read.assertSame
#print axioms JsProof.Test262.PromiseFlow.Read.checks
#print axioms JsProof.Test262.PromiseFlow.Read.finish
#print axioms JsProof.Test262.PromiseFlow.Read.freshError
#print axioms JsProof.Test262.PromiseFlow.Read.poison
#print axioms JsProof.Test262.PromiseFlow.Read.blank
#print axioms JsProof.Test262.PromiseFlow.Read.pending
#print axioms JsProof.Test262.PromiseFlow.Read.define
#print axioms JsProof.Test262.PromiseFlow.Read.getter
#print axioms JsProof.Test262.PromiseFlow.Read.endProperty
#print axioms JsProof.Test262.PromiseFlow.Read.Prepare
#print axioms JsProof.Test262.PromiseFlow.Read.savedGetter
#print axioms JsProof.Test262.PromiseFlow.Read.badDone
#print axioms JsProof.Test262.PromiseFlow.Read.badValue
#print axioms JsProof.Test262.PromiseFlow.Read.badCapability
#print axioms JsProof.Test262.PromiseFlow.Read.badThen
#print axioms JsProof.Test262.PromiseFlow.Read.badResolve
#print axioms JsProof.Test262.PromiseFlow.Read.prepare
#print axioms JsProof.Test262.PromiseFlow.Read.stepObject
#print axioms JsProof.Test262.PromiseFlow.Read.iterator
#print axioms JsProof.Test262.PromiseFlow.Read.resolveFault
#print axioms JsProof.Test262.PromiseFlow.Read.thenFault
#print axioms JsProof.Test262.PromiseFlow.Read.capabilityFault
#print axioms JsProof.Test262.PromiseFlow.Read.stopped
#print axioms JsProof.Test262.PromiseFlow.Read.savedResolve
#print axioms JsProof.Test262.PromiseFlow.Read.forward
#print axioms JsProof.Test262.PromiseFlow.Read.seed
#print axioms JsProof.Test262.PromiseFlow.Read.seeds
#print axioms JsProof.Test262.PromiseFlow.Read.cached
#print axioms JsProof.Test262.PromiseFlow.Read.lengthCheck
#print axioms JsProof.Test262.PromiseFlow.Read.pairCheck
#print axioms JsProof.Test262.PromiseFlow.Read.kindCheck
#print axioms JsProof.Test262.PromiseFlow.Read.shiftStart
#print axioms JsProof.Test262.PromiseFlow.Read.shift
#print axioms JsProof.Test262.PromiseFlow.Read.onResolve
#print axioms JsProof.Test262.PromiseFlow.Read.onThen
#print axioms JsProof.Test262.PromiseFlow.Read.refId
#print axioms JsProof.Test262.PromiseFlow.Read.ordered
#print axioms JsProof.Test262.PromiseFlow.Read.nonCallable
#print axioms JsProof.Test262.PromiseFlow.Read.slots
#print axioms JsProof.Test262.PromiseFlow.Read.badClass
#print axioms JsProof.Test262.PromiseFlow.Read.emptyFunction
#print axioms JsProof.Test262.PromiseFlow.Read.userBody
#print axioms JsProof.Test262.PromiseFlow.Read.thenable
#print axioms JsProof.Test262.PromiseFlow.Read.swap
#print axioms JsProof.Test262.PromiseFlow.Read.staticResolve
#print axioms JsProof.Test262.PromiseFlow.Read.speciesProperty
#print axioms JsProof.Test262.PromiseFlow.Read.speciesCase
#print axioms JsProof.Test262.PromiseFlow.parse
#print axioms JsProof.Test262.PromiseFlow.Pass
#print axioms JsProof.Test262.PromiseFlow.pass
#print axioms JsProof.Test262.PromiseFlow.Pass.checked
#print axioms JsProof.Test262.PromiseFlow.Pass.completed
#print axioms JsProof.Test262.PromiseFlow.Diagnostic
#print axioms JsProof.Test262.PromiseFlow.diagnose
#print axioms JsProof.Test262.PromiseFlow.Diagnostic.evidence
#print axioms JsProof.Test262.PromiseFlow.Tests.mixed
#print axioms JsProof.Test262.PromiseFlow.Tests.numeric
#print axioms JsProof.Test262.PromiseFlow.Tests.maskedWithText
#print axioms JsProof.Test262.PromiseFlow.Tests.maskedWrongCount
#print axioms JsProof.Test262.PromiseFlow.Tests.mixedUnicode
#print axioms JsProof.Test262.PromiseFlow.Tests.wrongInitializer
#print axioms JsProof.Test262.PromiseFlow.Tests.shadowed
#print axioms JsProof.Test262.PromiseFlow.Tests.throwASI
#print axioms JsProof.Test262.PromiseFlow.Tests.returnASI
#print axioms JsProof.Test262.PromiseFlow.Tests.tooLong
#print axioms JsProof.Test262.PromiseFlow.Tests.underscore
#print axioms JsProof.Test262.PromiseFlow.Tests.ident
#print axioms JsProof.Test262.PromiseFlow.Tests.suffix
#print axioms JsProof.Test262.PromiseFlow.Tests.leadingZero
#print axioms JsProof.Test262.PromiseFlow.Tests.spaced
#print axioms JsProof.Test262.PromiseFlow.Tests.oneBig
#print axioms JsProof.Test262.PromiseFlow.Tests.callable
#print axioms JsProof.Test262.PromiseFlow.Tests.hole
#print axioms JsProof.Test262.PromiseFlow.Tests.emptyLoop
#print axioms JsProof.Test262.PromiseFlow.Tests.reference
#print axioms JsProof.Test262.PromiseFlow.Tests.ordinary
#print axioms JsProof.Test262.PromiseFlow.Tests.test
#print axioms JsProof.Test262.PromiseFlow.Tests.wrongClose
#print axioms JsProof.Test262.PromiseFlow.Tests.unsupportedCleanup
#print axioms JsProof.Test262.PromiseFlow.Tests.shadowReference
#print axioms JsProof.Test262.PromiseFlow.Tests.extra
#print axioms JsProof.Test262.PromiseFlow.Tests.noTests
#print axioms JsProof.Test262.PromiseFlow.Tests.badKey
#print axioms JsProof.Test262.PromiseFlow.Tests.badMessage
#print axioms JsProof.Test262.PromiseFlow.Tests.exhausted
#print axioms JsProof.Test262.PromiseFlow.Tests.exhaustedNoClose
#print axioms JsProof.Test262.PromiseFlow.Tests.invalidRace
#print axioms JsProof.Test262.PromiseFlow.Tests.thenRead
#print axioms JsProof.Test262.PromiseFlow.Tests.thenCall
#print axioms JsProof.Test262.PromiseFlow.Tests.thenCount
#print axioms JsProof.Test262.PromiseFlow.Tests.thenSet
#print axioms JsProof.Test262.PromiseFlow.Tests.doneBeforeValue
#print axioms JsProof.Test262.PromiseFlow.Tests.valueFailure
#print axioms JsProof.Test262.PromiseFlow.Tests.noCloseDone
#print axioms JsProof.Test262.PromiseFlow.Tests.noCloseValue
#print axioms JsProof.Test262.PromiseFlow.Tests.emptyRace
#print axioms JsProof.Test262.PromiseFlow.Tests.emptyAny
#print axioms JsProof.Test262.PromiseFlow.Tests.someWin
#print axioms JsProof.Test262.PromiseFlow.Tests.firstWin
#print axioms JsProof.Test262.PromiseFlow.Tests.firstLose
#print axioms JsProof.Test262.PromiseFlow.Tests.allRejected
#print axioms JsProof.Test262.PromiseFlow.Tests.allComplete
#print axioms JsProof.Test262.PromiseFlow.Tests.rejectEarly
#print axioms JsProof.Test262.PromiseFlow.Tests.reasons
#print axioms JsProof.Test262.PromiseFlow.Tests.cachedRead
#print axioms JsProof.Test262.PromiseFlow.Tests.fourCalls
#print axioms JsProof.Test262.PromiseFlow.Tests.emptyAccessor
#print axioms JsProof.Test262.PromiseFlow.Tests.badReceiver
#print axioms JsProof.Test262.PromiseFlow.Tests.noForward
#print axioms JsProof.Test262.PromiseFlow.Tests.argumentSequence
#print axioms JsProof.Test262.PromiseFlow.Tests.receiverSequence
#print axioms JsProof.Test262.PromiseFlow.Tests.wrongSequence
#print axioms JsProof.Test262.PromiseFlow.Tests.wrongThis
#print axioms JsProof.Test262.PromiseFlow.Tests.wrongKind
#print axioms JsProof.Test262.PromiseFlow.Tests.wrongArity
#print axioms JsProof.Test262.PromiseFlow.Tests.wrongCount
#print axioms JsProof.Test262.PromiseFlow.Tests.wrongShift
#print axioms JsProof.Test262.PromiseFlow.Tests.oldReference
#print axioms JsProof.Test262.PromiseFlow.Tests.otherObject
#print axioms JsProof.Test262.PromiseFlow.Tests.newReference
#print axioms JsProof.Test262.PromiseFlow.Tests.badArrow
#print axioms JsProof.Test262.PromiseFlow.Tests.species
#print axioms JsProof.Test262.PromiseFlow.Tests.speciesEmpty
#print axioms JsProof.Test262.PromiseFlow.Tests.wrongProperty
#print axioms JsProof.Test262.PromiseFlow.Tests.unavailable
