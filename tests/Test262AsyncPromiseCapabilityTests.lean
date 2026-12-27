import Test262Reflexivity
import Test262AsyncPromiseCapability
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncPromiseCapability.Tests

private def verdict (src : String) : String := Id.run do
  let .ok input := lexAll src | return "unsupported"
  let some f := parse input | return "unsupported"
  let some s := f.run | return "blocked"
  if f.complete s then return "passed"
  match s.world.host.reports with
  | [v] => if v.truth then return "failed" else return "masked"
  | [] => return "missing"
  | _ => return "duplicate"

private def src_unusedPoison := "var thrown=new Test262Error();var P=function(executor){return new Promise(function(_,reject){executor(function(){throw thrown;},reject);});};P.resolve=function(){throw new Test262Error();};Promise.all.call(P,[]).then(function(){$DONE(\"failure\");},function(reason){if(reason!==thrown){$DONE(\"wrong\");return;}$DONE();});"
theorem unusedPoison : verdict src_unusedPoison = "passed" := by kernel_rfl

private def src_invokedInstead := "var thrown=new Test262Error();var P=function(executor){return new Promise(function(_,reject){executor(function(){throw thrown;},reject);});};P.resolve=function(){throw new Test262Error();};Promise.all.call(P,[0]).then(function(){$DONE(\"failure\");},function(reason){if(reason!==thrown){$DONE(\"wrong\");return;}$DONE();});"
theorem invokedInstead : verdict src_invokedInstead = "unsupported" := by kernel_rfl

private def src_missingException := "var thrown=new Test262Error();var P=function(executor){return new Promise(function(_,reject){executor(function(){return thrown;},reject);});};P.resolve=function(){throw new Test262Error();};Promise.all.call(P,[]).then(function(){$DONE(\"failure\");},function(reason){if(reason!==thrown){$DONE(\"wrong\");return;}$DONE();});"
theorem missingException : verdict src_missingException = "unsupported" := by kernel_rfl

private def src_restrictedThrow := "var thrown=new Test262Error();var P=function(executor){return new Promise(function(_,reject){executor(function(){throw/*\n*/thrown;},reject);});};P.resolve=function(){throw new Test262Error();};Promise.all.call(P,[]).then(function(){$DONE(\"failure\");},function(reason){if(reason!==thrown){$DONE(\"wrong\");return;}$DONE();});"
theorem restrictedThrow : verdict src_restrictedThrow = "unsupported" := by kernel_rfl

private def src_unequalObject := "var thrown=new Test262Error();var P=function(executor){return new Promise(function(_,reject){executor(function(){throw thrown;},reject);});};P.resolve=function(){throw new Test262Error();};Promise.all.call(P,[]).then(function(){$DONE(\"failure\");},function(reason){if(reason!==P){$DONE(\"wrong\");return;}$DONE();});"
theorem unequalObject : verdict src_unequalObject = "unsupported" := by kernel_rfl

private def src_noClose := "let callCount=0;let nextCount=0;let returnCount=0;let iter={[Symbol.iterator](){callCount++;return {next(){callCount++\nnextCount++;return {done:true};},return(){callCount++;returnCount++;return {};}};}};function P(executor){callCount++;return new Promise((_,reject)=>{callCount++;executor(()=>{callCount++;throw new Test262Error();},(...args)=>{callCount++;reject(...args);});});};P.resolve=Promise.resolve;Promise.any.call(P,iter).then(()=>{$DONE(\"unexpected\");},(reason)=>{assert.sameValue(nextCount,1);assert.sameValue(returnCount,0);assert.sameValue(callCount,5);}).then($DONE,$DONE);"
theorem noClose : verdict src_noClose = "passed" := by kernel_rfl

private def src_wrongNext := "let callCount=0;let nextCount=0;let returnCount=0;let iter={[Symbol.iterator](){callCount++;return {next(){callCount++\nnextCount++;return {done:true};},return(){callCount++;returnCount++;return {};}};}};function P(executor){callCount++;return new Promise((_,reject)=>{callCount++;executor(()=>{callCount++;throw new Test262Error();},(...args)=>{callCount++;reject(...args);});});};P.resolve=Promise.resolve;Promise.any.call(P,iter).then(()=>{$DONE(\"unexpected\");},(reason)=>{assert.sameValue(nextCount,0);assert.sameValue(returnCount,0);assert.sameValue(callCount,5);}).then($DONE,$DONE);"
theorem wrongNext : verdict src_wrongNext = "failed" := by kernel_rfl

private def src_wrongReturn := "let callCount=0;let nextCount=0;let returnCount=0;let iter={[Symbol.iterator](){callCount++;return {next(){callCount++\nnextCount++;return {done:true};},return(){callCount++;returnCount++;return {};}};}};function P(executor){callCount++;return new Promise((_,reject)=>{callCount++;executor(()=>{callCount++;throw new Test262Error();},(...args)=>{callCount++;reject(...args);});});};P.resolve=Promise.resolve;Promise.any.call(P,iter).then(()=>{$DONE(\"unexpected\");},(reason)=>{assert.sameValue(nextCount,1);assert.sameValue(returnCount,1);assert.sameValue(callCount,5);}).then($DONE,$DONE);"
theorem wrongReturn : verdict src_wrongReturn = "failed" := by kernel_rfl

private def src_wrongCalls := "let callCount=0;let nextCount=0;let returnCount=0;let iter={[Symbol.iterator](){callCount++;return {next(){callCount++\nnextCount++;return {done:true};},return(){callCount++;returnCount++;return {};}};}};function P(executor){callCount++;return new Promise((_,reject)=>{callCount++;executor(()=>{callCount++;throw new Test262Error();},(...args)=>{callCount++;reject(...args);});});};P.resolve=Promise.resolve;Promise.any.call(P,iter).then(()=>{$DONE(\"unexpected\");},(reason)=>{assert.sameValue(nextCount,1);assert.sameValue(returnCount,0);assert.sameValue(callCount,4);}).then($DONE,$DONE);"
theorem wrongCalls : verdict src_wrongCalls = "failed" := by kernel_rfl

private def src_differentIteration := "let callCount=0;let nextCount=0;let returnCount=0;let iter={[Symbol.iterator](){callCount++;return {next(){callCount++\nnextCount++;return {done:false};},return(){callCount++;returnCount++;return {};}};}};function P(executor){callCount++;return new Promise((_,reject)=>{callCount++;executor(()=>{callCount++;throw new Test262Error();},(...args)=>{callCount++;reject(...args);});});};P.resolve=Promise.resolve;Promise.any.call(P,iter).then(()=>{$DONE(\"unexpected\");},(reason)=>{assert.sameValue(nextCount,1);assert.sameValue(returnCount,0);assert.sameValue(callCount,5);}).then($DONE,$DONE);"
theorem differentIteration : verdict src_differentIteration = "unsupported" := by kernel_rfl

private def src_wrongASI := "let callCount=0;let nextCount=0;let returnCount=0;let iter={[Symbol.iterator](){callCount++;return {next(){callCount++ nextCount++;return {done:true};},return(){callCount++;returnCount++;return {};}};}};function P(executor){callCount++;return new Promise((_,reject)=>{callCount++;executor(()=>{callCount++;throw new Test262Error();},(...args)=>{callCount++;reject(...args);});});};P.resolve=Promise.resolve;Promise.any.call(P,iter).then(()=>{$DONE(\"unexpected\");},(reason)=>{assert.sameValue(nextCount,1);assert.sameValue(returnCount,0);assert.sameValue(callCount,5);}).then($DONE,$DONE);"
theorem wrongASI : verdict src_wrongASI = "unsupported" := by kernel_rfl

private def src_postBreak := "let callCount=0;let nextCount=0;let returnCount=0;let iter={[Symbol.iterator](){callCount++;return {next(){callCount++\nnextCount\n++;return {done:true};},return(){callCount++;returnCount++;return {};}};}};function P(executor){callCount++;return new Promise((_,reject)=>{callCount++;executor(()=>{callCount++;throw new Test262Error();},(...args)=>{callCount++;reject(...args);});});};P.resolve=Promise.resolve;Promise.any.call(P,iter).then(()=>{$DONE(\"unexpected\");},(reason)=>{assert.sameValue(nextCount,1);assert.sameValue(returnCount,0);assert.sameValue(callCount,5);}).then($DONE,$DONE);"
theorem postBreak : verdict src_postBreak = "unsupported" := by kernel_rfl

private def src_unusedReturnShape := "let callCount=0;let nextCount=0;let returnCount=0;let iter={[Symbol.iterator](){callCount++;return {next(){callCount++\nnextCount++;return {done:true};},return(){callCount++;returnCount++;throw 0;}};}};function P(executor){callCount++;return new Promise((_,reject)=>{callCount++;executor(()=>{callCount++;throw new Test262Error();},(...args)=>{callCount++;reject(...args);});});};P.resolve=Promise.resolve;Promise.any.call(P,iter).then(()=>{$DONE(\"unexpected\");},(reason)=>{assert.sameValue(nextCount,1);assert.sameValue(returnCount,0);assert.sameValue(callCount,5);}).then($DONE,$DONE);"
theorem unusedReturnShape : verdict src_unusedReturnShape = "unsupported" := by kernel_rfl

private def src_singleItem := "let callCount=0;let thrown=new Test262Error();function P(executor){callCount++;return new Promise((_,reject)=>{callCount++;executor(()=>{callCount++;throw thrown;},(...args)=>{callCount++;reject(...args);});});};P.resolve=Promise.resolve;Promise.any.call(P,[42]).then(()=>{$DONE(\"bad\");},(error)=>{assert.sameValue(thrown,error);assert.sameValue(callCount,6);}).then($DONE,$DONE);"
theorem singleItem : verdict src_singleItem = "passed" := by kernel_rfl

private def src_wrongCount := "let callCount=0;let thrown=new Test262Error();function P(executor){callCount++;return new Promise((_,reject)=>{callCount++;executor(()=>{callCount++;throw thrown;},(...args)=>{callCount++;reject(...args);});});};P.resolve=Promise.resolve;Promise.any.call(P,[42]).then(()=>{$DONE(\"bad\");},(error)=>{assert.sameValue(thrown,error);assert.sameValue(callCount,5);}).then($DONE,$DONE);"
theorem wrongCount : verdict src_wrongCount = "failed" := by kernel_rfl

private def src_wrongElement := "let callCount=0;let thrown=new Test262Error();function P(executor){callCount++;return new Promise((_,reject)=>{callCount++;executor(()=>{callCount++;throw thrown;},(...args)=>{callCount++;reject(...args);});});};P.resolve=Promise.resolve;Promise.any.call(P,[42,42]).then(()=>{$DONE(\"bad\");},(error)=>{assert.sameValue(thrown,error);assert.sameValue(callCount,6);}).then($DONE,$DONE);"
theorem wrongElement : verdict src_wrongElement = "unsupported" := by kernel_rfl

private def src_spreadField := "let callCount=0;let thrown=new Test262Error();function P(executor){callCount++;return new Promise((_,reject)=>{callCount++;executor(()=>{callCount++;throw thrown;},(...args)=>{callCount++;reject(args);});});};P.resolve=Promise.resolve;Promise.any.call(P,[42]).then(()=>{$DONE(\"bad\");},(error)=>{assert.sameValue(thrown,error);assert.sameValue(callCount,6);}).then($DONE,$DONE);"
theorem spreadField : verdict src_spreadField = "unsupported" := by kernel_rfl

private def src_splitEllipsis := "let callCount=0;let thrown=new Test262Error();function P(executor){callCount++;return new Promise((_,reject)=>{callCount++;executor(()=>{callCount++;throw thrown;},(. . .args)=>{callCount++;reject(...args);});});};P.resolve=Promise.resolve;Promise.any.call(P,[42]).then(()=>{$DONE(\"bad\");},(error)=>{assert.sameValue(thrown,error);assert.sameValue(callCount,6);}).then($DONE,$DONE);"
theorem splitEllipsis : verdict src_splitEllipsis = "unsupported" := by kernel_rfl

private def src_splitArrow := "let callCount=0;let thrown=new Test262Error();function P(executor){callCount++;return new Promise((_,reject)\n=>{callCount++;executor(()=>{callCount++;throw thrown;},(...args)=>{callCount++;reject(...args);});});};P.resolve=Promise.resolve;Promise.any.call(P,[42]).then(()=>{$DONE(\"bad\");},(error)=>{assert.sameValue(thrown,error);assert.sameValue(callCount,6);}).then($DONE,$DONE);"
theorem splitArrow : verdict src_splitArrow = "unsupported" := by kernel_rfl

private def src_wrongPromise := "let callCount=0;let thrown=new Test262Error();function P(executor){callCount++;return new Promise((_,reject)=>{callCount++;executor(()=>{callCount++;throw new Test262Error();},(...args)=>{callCount++;reject(...args);});});};P.resolve=Promise.resolve;Promise.any.call(P,[42]).then(()=>{$DONE(\"bad\");},(error)=>{assert.sameValue(thrown,error);assert.sameValue(callCount,6);}).then($DONE,$DONE);"
theorem wrongPromise : verdict src_wrongPromise = "unsupported" := by kernel_rfl

private def src_externalResult := "var createBadPromise=false;var object={};class P extends Promise{constructor(executor){if(createBadPromise){executor(function(v){assert.sameValue(v,object);$DONE();},function(e){$DONE(e);});return object;}return super(executor);}}var p=P.resolve(object);createBadPromise=true;var q=p.then();createBadPromise=false;assert.sameValue(q,object);"
theorem externalResult : verdict src_externalResult = "passed" := by kernel_rfl

private def src_rebound := "var createBadPromise=false;var object={};class P extends Promise{constructor(executor){if(createBadPromise){executor(function(v){assert.sameValue(v,object);$DONE();},function(e){$DONE(e);});return object;}return super(executor);}}var p=P.resolve(object);createBadPromise=false;var q=p.then();createBadPromise=false;assert.sameValue(q,object);"
theorem rebound : verdict src_rebound = "unsupported" := by kernel_rfl

private def src_changedIdentity := "var createBadPromise=false;var object={};class P extends Promise{constructor(executor){if(createBadPromise){executor(function(v){assert.sameValue(v,object);$DONE();},function(e){$DONE(e);});return {};}return super(executor);}}var p=P.resolve(object);createBadPromise=true;var q=p.then();createBadPromise=false;assert.sameValue(q,object);"
theorem changedIdentity : verdict src_changedIdentity = "unsupported" := by kernel_rfl

private def src_lostReturn := "var createBadPromise=false;var object={};class P extends Promise{constructor(executor){if(createBadPromise){executor(function(v){assert.sameValue(v,object);$DONE();},function(e){$DONE(e);});return\nobject;}return super(executor);}}var p=P.resolve(object);createBadPromise=true;var q=p.then();createBadPromise=false;assert.sameValue(q,object);"
theorem lostReturn : verdict src_lostReturn = "unsupported" := by kernel_rfl

private def src_extraCode := "var createBadPromise=false;var object={};class P extends Promise{constructor(executor){if(createBadPromise){executor(function(v){assert.sameValue(v,object);$DONE();},function(e){$DONE(e);});return object;}return super(executor);}}var p=P.resolve(object);createBadPromise=true;var q=p.then(()=>{});createBadPromise=false;assert.sameValue(q,object);"
theorem extraCode : verdict src_extraCode = "unsupported" := by kernel_rfl

private def src_savedSelf := "var self,resolve;var builtinResolve=Promise.resolve;var thenable={then:function(r){resolve=r;}};try{Promise.resolve=function(v){return v;};self=Promise.race([thenable]);}finally{Promise.resolve=builtinResolve;}resolve(self);self.then(function(){$DONE(\"failure\");},function(value){if(!value){$DONE(\"empty\");return;}if(value.constructor!==TypeError){$DONE(\"bad\");return;}$DONE();});"
theorem savedSelf : verdict src_savedSelf = "passed" := by kernel_rfl

private def src_wrongTarget := "var self,resolve;var builtinResolve=Promise.resolve;var thenable={then:function(r){resolve=r;}};try{Promise.resolve=function(v){return v;};self=Promise.race([thenable]);}finally{Promise.resolve=builtinResolve;}resolve(thenable);self.then(function(){$DONE(\"failure\");},function(value){if(!value){$DONE(\"empty\");return;}if(value.constructor!==TypeError){$DONE(\"bad\");return;}$DONE();});"
theorem wrongTarget : verdict src_wrongTarget = "unsupported" := by kernel_rfl

private def src_wrongRestore := "var self,resolve;var builtinResolve=Promise.resolve;var thenable={then:function(r){resolve=r;}};try{Promise.resolve=function(v){return v;};self=Promise.race([thenable]);}finally{Promise.resolve=resolve;}resolve(self);self.then(function(){$DONE(\"failure\");},function(value){if(!value){$DONE(\"empty\");return;}if(value.constructor!==TypeError){$DONE(\"bad\");return;}$DONE();});"
theorem wrongRestore : verdict src_wrongRestore = "unsupported" := by kernel_rfl

private def src_droppedValue := "var self,resolve;var builtinResolve=Promise.resolve;var thenable={then:function(r){resolve=r;}};try{Promise.resolve=function(v){return\nv;};self=Promise.race([thenable]);}finally{Promise.resolve=builtinResolve;}resolve(self);self.then(function(){$DONE(\"failure\");},function(value){if(!value){$DONE(\"empty\");return;}if(value.constructor!==TypeError){$DONE(\"bad\");return;}$DONE();});"
theorem droppedValue : verdict src_droppedValue = "unsupported" := by kernel_rfl

private def src_selfThroughConstructor := "var resolve,reject;var promise=new Promise(function(_resolve,_reject){resolve=_resolve;reject=_reject;});var P=function(executor){executor(resolve,reject);return promise;};Promise.resolve.call(P,promise).then(function(){$DONE(\"failure\");},function(value){if(!value){$DONE(\"empty\");return;}if(value.constructor!==TypeError){$DONE(\"bad\");return;}$DONE();});"
theorem selfThroughConstructor : verdict src_selfThroughConstructor = "passed" := by kernel_rfl

private def src_swappedPair := "var resolve,reject;var promise=new Promise(function(_resolve,_reject){resolve=_resolve;reject=_reject;});var P=function(executor){executor(reject,resolve);return promise;};Promise.resolve.call(P,promise).then(function(){$DONE(\"failure\");},function(value){if(!value){$DONE(\"empty\");return;}if(value.constructor!==TypeError){$DONE(\"bad\");return;}$DONE();});"
theorem swappedPair : verdict src_swappedPair = "unsupported" := by kernel_rfl

private def src_wrongType := "var resolve,reject;var promise=new Promise(function(_resolve,_reject){resolve=_resolve;reject=_reject;});var P=function(executor){executor(resolve,reject);return promise;};Promise.resolve.call(P,promise).then(function(){$DONE(\"failure\");},function(value){if(!value){$DONE(\"empty\");return;}if(value.constructor!==Error){$DONE(\"bad\");return;}$DONE();});"
theorem wrongType : verdict src_wrongType = "unsupported" := by kernel_rfl

private def src_missedComparison := "var resolve,reject;var promise=new Promise(function(_resolve,_reject){resolve=_resolve;reject=_reject;});var P=function(executor){executor(resolve,reject);return promise;};Promise.resolve.call(P,promise).then(function(){$DONE(\"failure\");},function(value){if(!value){$DONE(\"empty\");return;}if(value.constructor! ==TypeError){$DONE(\"bad\");return;}$DONE();});"
theorem missedComparison : verdict src_missedComparison = "unsupported" := by kernel_rfl

private def src_customThen := "var value={};var thenableValue={then:function(resolve){resolve(value);}};var thenable=new Promise(function(resolve){resolve();});thenable.then=function(resolve){resolve(thenableValue);};Promise.race([thenable]).then(function(val){if(val!==value){$DONE(\"bad\");return;}$DONE();},function(){$DONE(\"failure\");});"
theorem customThen : verdict src_customThen = "passed" := by kernel_rfl

private def src_cycles := "var value={};var thenableValue={then:function(resolve){resolve(thenableValue);}};var thenable=new Promise(function(resolve){resolve();});thenable.then=function(resolve){resolve(thenableValue);};Promise.race([thenable]).then(function(val){if(val!==value){$DONE(\"bad\");return;}$DONE();},function(){$DONE(\"failure\");});"
theorem cycles : verdict src_cycles = "unsupported" := by kernel_rfl

private def src_missingBridge := "var value={};var thenableValue={then:function(resolve){resolve(value);}};var thenable=new Promise(function(resolve){resolve();});thenable.then=function(resolve){resolve(value);};Promise.race([thenable]).then(function(val){if(val!==value){$DONE(\"bad\");return;}$DONE();},function(){$DONE(\"failure\");});"
theorem missingBridge : verdict src_missingBridge = "unsupported" := by kernel_rfl

private def src_unconsumed := "var value={};var thenableValue={then:function(resolve){resolve(value);}};var thenable=new Promise(function(resolve){resolve();});$DONE();thenable.then=function(resolve){resolve(thenableValue);};Promise.race([thenable]).then(function(val){if(val!==value){$DONE(\"bad\");return;}$DONE();},function(){$DONE(\"failure\");});"
theorem unconsumed : verdict src_unconsumed = "unsupported" := by kernel_rfl

end JsProof.Test262.AsyncPromiseCapability.Tests

#print axioms JsProof.Test262.AsyncPromiseCapability.Counts
#print axioms JsProof.Test262.AsyncPromiseCapability.File
#print axioms JsProof.Test262.AsyncPromiseCapability.File.exotic
#print axioms JsProof.Test262.AsyncPromiseCapability.File.chained
#print axioms JsProof.Test262.AsyncPromiseCapability.File.expected
#print axioms JsProof.Test262.AsyncPromiseCapability.Reason
#print axioms JsProof.Test262.AsyncPromiseCapability.Resolver
#print axioms JsProof.Test262.AsyncPromiseCapability.Capability
#print axioms JsProof.Test262.AsyncPromiseCapability.Builder
#print axioms JsProof.Test262.AsyncPromiseCapability.Position
#print axioms JsProof.Test262.AsyncPromiseCapability.Action
#print axioms JsProof.Test262.AsyncPromiseCapability.State
#print axioms JsProof.Test262.AsyncPromiseCapability.Action.counted
#print axioms JsProof.Test262.AsyncPromiseCapability.Action.advances
#print axioms JsProof.Test262.AsyncPromiseCapability.Action.returns
#print axioms JsProof.Test262.AsyncPromiseCapability.State.counts
#print axioms JsProof.Test262.AsyncPromiseCapability.Target
#print axioms JsProof.Test262.AsyncPromiseCapability.Move
#print axioms JsProof.Test262.AsyncPromiseCapability.Flow
#print axioms JsProof.Test262.AsyncPromiseCapability.Flow.pure
#print axioms JsProof.Test262.AsyncPromiseCapability.Flow.bind
#print axioms JsProof.Test262.AsyncPromiseCapability.flowMonad
#print axioms JsProof.Test262.AsyncPromiseCapability.unavailable
#print axioms JsProof.Test262.AsyncPromiseCapability.snapshot
#print axioms JsProof.Test262.AsyncPromiseCapability.record
#print axioms JsProof.Test262.AsyncPromiseCapability.setOverride
#print axioms JsProof.Test262.AsyncPromiseCapability.setDerived
#print axioms JsProof.Test262.AsyncPromiseCapability.nativeStep
#print axioms JsProof.Test262.AsyncPromiseCapability.update
#print axioms JsProof.Test262.AsyncPromiseCapability.allocate
#print axioms JsProof.Test262.AsyncPromiseCapability.reserve
#print axioms JsProof.Test262.AsyncPromiseCapability.method
#print axioms JsProof.Test262.AsyncPromiseCapability.attempt
#print axioms JsProof.Test262.AsyncPromiseCapability.verify
#print axioms JsProof.Test262.AsyncPromiseCapability.fresh
#print axioms JsProof.Test262.AsyncPromiseCapability.exposed
#print axioms JsProof.Test262.AsyncPromiseCapability.Flow.erase
#print axioms JsProof.Test262.AsyncPromiseCapability.Flow.return_then
#print axioms JsProof.Test262.AsyncPromiseCapability.Flow.preserved
#print axioms JsProof.Test262.AsyncPromiseCapability.native
#print axioms JsProof.Test262.AsyncPromiseCapability.supplied
#print axioms JsProof.Test262.AsyncPromiseCapability.construct
#print axioms JsProof.Test262.AsyncPromiseCapability.Completion
#print axioms JsProof.Test262.AsyncPromiseCapability.Reason.value
#print axioms JsProof.Test262.AsyncPromiseCapability.Resolver.invoke
#print axioms JsProof.Test262.AsyncPromiseCapability.resolveAs
#print axioms JsProof.Test262.AsyncPromiseCapability.supplied_pair
#print axioms JsProof.Test262.AsyncPromiseCapability.saved_pair
#print axioms JsProof.Test262.AsyncPromiseCapability.reuse_native
#print axioms JsProof.Test262.AsyncPromiseCapability.raising
#print axioms JsProof.Test262.AsyncPromiseCapability.external_pair
#print axioms JsProof.Test262.AsyncPromiseCapability.Iterable
#print axioms JsProof.Test262.AsyncPromiseCapability.Cursor
#print axioms JsProof.Test262.AsyncPromiseCapability.advance
#print axioms JsProof.Test262.AsyncPromiseCapability.close
#print axioms JsProof.Test262.AsyncPromiseCapability.aggregate
#print axioms JsProof.Test262.AsyncPromiseCapability.resultArray
#print axioms JsProof.Test262.AsyncPromiseCapability.Combinator
#print axioms JsProof.Test262.AsyncPromiseCapability.perform
#print axioms JsProof.Test262.AsyncPromiseCapability.rejectOutcome
#print axioms JsProof.Test262.AsyncPromiseCapability.ifAbrupt
#print axioms JsProof.Test262.AsyncPromiseCapability.collect
#print axioms JsProof.Test262.AsyncPromiseCapability.empty
#print axioms JsProof.Test262.AsyncPromiseCapability.exhausted
#print axioms JsProof.Test262.AsyncPromiseCapability.aborted
#print axioms JsProof.Test262.AsyncPromiseCapability.finished_before_error
#print axioms JsProof.Test262.AsyncPromiseCapability.live_before_error
#print axioms JsProof.Test262.AsyncPromiseCapability.abrupt_after_done
#print axioms JsProof.Test262.AsyncPromiseCapability.thrown
#print axioms JsProof.Test262.AsyncPromiseCapability.emptyLog
#print axioms JsProof.Test262.AsyncPromiseCapability.forwarded
#print axioms JsProof.Test262.AsyncPromiseCapability.exhaustedLog
#print axioms JsProof.Test262.AsyncPromiseCapability.abortLog
#print axioms JsProof.Test262.AsyncPromiseCapability.outerRejected
#print axioms JsProof.Test262.AsyncPromiseCapability.empty_throws
#print axioms JsProof.Test262.AsyncPromiseCapability.no_close
#print axioms JsProof.Test262.AsyncPromiseCapability.live_close
#print axioms JsProof.Test262.AsyncPromiseCapability.staticResolve
#print axioms JsProof.Test262.AsyncPromiseCapability.own
#print axioms JsProof.Test262.AsyncPromiseCapability.saveResolver
#print axioms JsProof.Test262.AsyncPromiseCapability.capture
#print axioms JsProof.Test262.AsyncPromiseCapability.raceSelf
#print axioms JsProof.Test262.AsyncPromiseCapability.resolveSelf
#print axioms JsProof.Test262.AsyncPromiseCapability.selfInput
#print axioms JsProof.Test262.AsyncPromiseCapability.capturedActions
#print axioms JsProof.Test262.AsyncPromiseCapability.restored
#print axioms JsProof.Test262.AsyncPromiseCapability.captured_pair
#print axioms JsProof.Test262.AsyncPromiseCapability.self
#print axioms JsProof.Test262.AsyncPromiseCapability.methodCode
#print axioms JsProof.Test262.AsyncPromiseCapability.customRace
#print axioms JsProof.Test262.AsyncPromiseCapability.deferred
#print axioms JsProof.Test262.AsyncPromiseCapability.transfer
#print axioms JsProof.Test262.AsyncPromiseCapability.passTag
#print axioms JsProof.Test262.AsyncPromiseCapability.subscribe
#print axioms JsProof.Test262.AsyncPromiseCapability.subscribe_local
#print axioms JsProof.Test262.AsyncPromiseCapability.externalThen
#print axioms JsProof.Test262.AsyncPromiseCapability.derived
#print axioms JsProof.Test262.AsyncPromiseCapability.no_result_slot
#print axioms JsProof.Test262.AsyncPromiseCapability.count
#print axioms JsProof.Test262.AsyncPromiseCapability.notify
#print axioms JsProof.Test262.AsyncPromiseCapability.wrong
#print axioms JsProof.Test262.AsyncPromiseCapability.identityGuard
#print axioms JsProof.Test262.AsyncPromiseCapability.File.listener
#print axioms JsProof.Test262.AsyncPromiseCapability.File.readCounters
#print axioms JsProof.Test262.AsyncPromiseCapability.connect
#print axioms JsProof.Test262.AsyncPromiseCapability.observe
#print axioms JsProof.Test262.AsyncPromiseCapability.File.program
#print axioms JsProof.Test262.AsyncPromiseCapability.Ready
#print axioms JsProof.Test262.AsyncPromiseCapability.File.launch
#print axioms JsProof.Test262.AsyncPromiseCapability.launch_iff
#print axioms JsProof.Test262.AsyncPromiseCapability.launch_segment
#print axioms JsProof.Test262.AsyncPromiseCapability.opportunity
#print axioms JsProof.Test262.AsyncPromiseCapability.schedule
#print axioms JsProof.Test262.AsyncPromiseCapability.File.target
#print axioms JsProof.Test262.AsyncPromiseCapability.File.log
#print axioms JsProof.Test262.AsyncPromiseCapability.Prepared
#print axioms JsProof.Test262.AsyncPromiseCapability.prepare
#print axioms JsProof.Test262.AsyncPromiseCapability.receiver
#print axioms JsProof.Test262.AsyncPromiseCapability.externalCall
#print axioms JsProof.Test262.AsyncPromiseCapability.handle
#print axioms JsProof.Test262.AsyncPromiseCapability.File.engine
#print axioms JsProof.Test262.AsyncPromiseCapability.external_segment
#print axioms JsProof.Test262.AsyncPromiseCapability.handle_segment
#print axioms JsProof.Test262.AsyncPromiseCapability.job_effects
#print axioms JsProof.Test262.AsyncPromiseCapability.job_promises
#print axioms JsProof.Test262.AsyncPromiseCapability.delivered
#print axioms JsProof.Test262.AsyncPromiseCapability.later_ignored
#print axioms JsProof.Test262.AsyncPromiseCapability.Snapshot
#print axioms JsProof.Test262.AsyncPromiseCapability.File.run
#print axioms JsProof.Test262.AsyncPromiseCapability.File.Execution
#print axioms JsProof.Test262.AsyncPromiseCapability.File.run_iff
#print axioms JsProof.Test262.AsyncPromiseCapability.File.Execution.unique
#print axioms JsProof.Test262.AsyncPromiseCapability.File.Execution.prepared
#print axioms JsProof.Test262.AsyncPromiseCapability.File.Execution.order
#print axioms JsProof.Test262.AsyncPromiseCapability.File.Execution.effects
#print axioms JsProof.Test262.AsyncPromiseCapability.File.Execution.atMostOnce
#print axioms JsProof.Test262.AsyncPromiseCapability.File.Execution.host_events
#print axioms JsProof.Test262.AsyncPromiseCapability.Cell
#print axioms JsProof.Test262.AsyncPromiseCapability.Cell.value
#print axioms JsProof.Test262.AsyncPromiseCapability.cell
#print axioms JsProof.Test262.AsyncPromiseCapability.ledger
#print axioms JsProof.Test262.AsyncPromiseCapability.Layout
#print axioms JsProof.Test262.AsyncPromiseCapability.cell_iff
#print axioms JsProof.Test262.AsyncPromiseCapability.ledger_iff
#print axioms JsProof.Test262.AsyncPromiseCapability.completeCell
#print axioms JsProof.Test262.AsyncPromiseCapability.File.layout
#print axioms JsProof.Test262.AsyncPromiseCapability.File.complete
#print axioms JsProof.Test262.AsyncPromiseCapability.File.Success
#print axioms JsProof.Test262.AsyncPromiseCapability.File.check
#print axioms JsProof.Test262.AsyncPromiseCapability.File.check_iff
#print axioms JsProof.Test262.AsyncPromiseCapability.File.Post
#print axioms JsProof.Test262.AsyncPromiseCapability.File.Success.post
#print axioms JsProof.Test262.AsyncPromiseCapability.inner_pending
#print axioms JsProof.Test262.AsyncPromiseCapability.external_object
#print axioms JsProof.Test262.AsyncPromiseCapability.Tokens
#print axioms JsProof.Test262.AsyncPromiseCapability.Reader
#print axioms JsProof.Test262.AsyncPromiseCapability.extra
#print axioms JsProof.Test262.AsyncPromiseCapability.scan
#print axioms JsProof.Test262.AsyncPromiseCapability.lexAll
#print axioms JsProof.Test262.AsyncPromiseCapability.Scanned
#print axioms JsProof.Test262.AsyncPromiseCapability.scan_sound
#print axioms JsProof.Test262.AsyncPromiseCapability.nextLineRestricted
#print axioms JsProof.Test262.AsyncPromiseCapability.arrow
#print axioms JsProof.Test262.AsyncPromiseCapability.host
#print axioms JsProof.Test262.AsyncPromiseCapability.diagnostic
#print axioms JsProof.Test262.AsyncPromiseCapability.failure
#print axioms JsProof.Test262.AsyncPromiseCapability.unlessBody
#print axioms JsProof.Test262.AsyncPromiseCapability.success
#print axioms JsProof.Test262.AsyncPromiseCapability.identity
#print axioms JsProof.Test262.AsyncPromiseCapability.thenBlock
#print axioms JsProof.Test262.AsyncPromiseCapability.same
#print axioms JsProof.Test262.AsyncPromiseCapability.sameNumber
#print axioms JsProof.Test262.AsyncPromiseCapability.useIntrinsic
#print axioms JsProof.Test262.AsyncPromiseCapability.capabilityConstructor
#print axioms JsProof.Test262.AsyncPromiseCapability.resolverMethod
#print axioms JsProof.Test262.AsyncPromiseCapability.readEmpty
#print axioms JsProof.Test262.AsyncPromiseCapability.readDerived
#print axioms JsProof.Test262.AsyncPromiseCapability.declareCounter
#print axioms JsProof.Test262.AsyncPromiseCapability.postIncrement
#print axioms JsProof.Test262.AsyncPromiseCapability.bump
#print axioms JsProof.Test262.AsyncPromiseCapability.readIterator
#print axioms JsProof.Test262.AsyncPromiseCapability.throwing
#print axioms JsProof.Test262.AsyncPromiseCapability.rejecting
#print axioms JsProof.Test262.AsyncPromiseCapability.countedConstructor
#print axioms JsProof.Test262.AsyncPromiseCapability.unexpected
#print axioms JsProof.Test262.AsyncPromiseCapability.readAny
#print axioms JsProof.Test262.AsyncPromiseCapability.readCustom
#print axioms JsProof.Test262.AsyncPromiseCapability.selfGuard
#print axioms JsProof.Test262.AsyncPromiseCapability.readRaceSelf
#print axioms JsProof.Test262.AsyncPromiseCapability.readResolveSelf
#print axioms JsProof.Test262.AsyncPromiseCapability.readFile
#print axioms JsProof.Test262.AsyncPromiseCapability.parse
#print axioms JsProof.Test262.AsyncPromiseCapability.parse_iff
#print axioms JsProof.Test262.AsyncPromiseCapability.Pass
#print axioms JsProof.Test262.AsyncPromiseCapability.pass
#print axioms JsProof.Test262.AsyncPromiseCapability.Pass.checked
#print axioms JsProof.Test262.AsyncPromiseCapability.Pass.completed
#print axioms JsProof.Test262.AsyncPromiseCapability.Tests.unusedPoison
#print axioms JsProof.Test262.AsyncPromiseCapability.Tests.invokedInstead
#print axioms JsProof.Test262.AsyncPromiseCapability.Tests.missingException
#print axioms JsProof.Test262.AsyncPromiseCapability.Tests.restrictedThrow
#print axioms JsProof.Test262.AsyncPromiseCapability.Tests.unequalObject
#print axioms JsProof.Test262.AsyncPromiseCapability.Tests.noClose
#print axioms JsProof.Test262.AsyncPromiseCapability.Tests.wrongNext
#print axioms JsProof.Test262.AsyncPromiseCapability.Tests.wrongReturn
#print axioms JsProof.Test262.AsyncPromiseCapability.Tests.wrongCalls
#print axioms JsProof.Test262.AsyncPromiseCapability.Tests.differentIteration
#print axioms JsProof.Test262.AsyncPromiseCapability.Tests.wrongASI
#print axioms JsProof.Test262.AsyncPromiseCapability.Tests.postBreak
#print axioms JsProof.Test262.AsyncPromiseCapability.Tests.unusedReturnShape
#print axioms JsProof.Test262.AsyncPromiseCapability.Tests.singleItem
#print axioms JsProof.Test262.AsyncPromiseCapability.Tests.wrongCount
#print axioms JsProof.Test262.AsyncPromiseCapability.Tests.wrongElement
#print axioms JsProof.Test262.AsyncPromiseCapability.Tests.spreadField
#print axioms JsProof.Test262.AsyncPromiseCapability.Tests.splitEllipsis
#print axioms JsProof.Test262.AsyncPromiseCapability.Tests.splitArrow
#print axioms JsProof.Test262.AsyncPromiseCapability.Tests.wrongPromise
#print axioms JsProof.Test262.AsyncPromiseCapability.Tests.externalResult
#print axioms JsProof.Test262.AsyncPromiseCapability.Tests.rebound
#print axioms JsProof.Test262.AsyncPromiseCapability.Tests.changedIdentity
#print axioms JsProof.Test262.AsyncPromiseCapability.Tests.lostReturn
#print axioms JsProof.Test262.AsyncPromiseCapability.Tests.extraCode
#print axioms JsProof.Test262.AsyncPromiseCapability.Tests.savedSelf
#print axioms JsProof.Test262.AsyncPromiseCapability.Tests.wrongTarget
#print axioms JsProof.Test262.AsyncPromiseCapability.Tests.wrongRestore
#print axioms JsProof.Test262.AsyncPromiseCapability.Tests.droppedValue
#print axioms JsProof.Test262.AsyncPromiseCapability.Tests.selfThroughConstructor
#print axioms JsProof.Test262.AsyncPromiseCapability.Tests.swappedPair
#print axioms JsProof.Test262.AsyncPromiseCapability.Tests.wrongType
#print axioms JsProof.Test262.AsyncPromiseCapability.Tests.missedComparison
#print axioms JsProof.Test262.AsyncPromiseCapability.Tests.customThen
#print axioms JsProof.Test262.AsyncPromiseCapability.Tests.cycles
#print axioms JsProof.Test262.AsyncPromiseCapability.Tests.missingBridge
#print axioms JsProof.Test262.AsyncPromiseCapability.Tests.unconsumed
