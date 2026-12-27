import Test262Reflexivity
import Test262PromiseTail
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.PromiseTail.Tests

private def verdict (src : String) : String := Id.run do
  let .ok input := lexAll src | return "unsupported"
  let some f := parse input | return "unsupported"
  if f.check then return "passed"
  if f.verify true false then return "asyncClean"
  if f.diagnostic false then return "unhandled"
  if f.diagnostic true then return "asyncUnhandled"
  return "failed"

private def src_base := "class FooPromise extends Promise { static get [Symbol.species](){ return Promise; } } var p = Promise.resolve().finally(()=>FooPromise.resolve()); assert.sameValue(p instanceof Promise,true); assert.sameValue(p instanceof FooPromise,false);"
theorem base : verdict src_base = "passed" := by kernel_rfl

private def src_initialRejected := "class FooPromise extends Promise { static get [Symbol.species](){ return Promise; } } var p = Promise.reject().finally(()=>FooPromise.resolve()); assert.sameValue(p instanceof Promise,true); assert.sameValue(p instanceof FooPromise,false);"
theorem initialRejected : verdict src_initialRejected = "unhandled" := by kernel_rfl

private def src_cleanupRejected := "class FooPromise extends Promise { static get [Symbol.species](){ return Promise; } } var p = Promise.resolve().finally(()=>FooPromise.reject()); assert.sameValue(p instanceof Promise,true); assert.sameValue(p instanceof FooPromise,false);"
theorem cleanupRejected : verdict src_cleanupRejected = "unhandled" := by kernel_rfl

private def src_bothRejected := "class FooPromise extends Promise { static get [Symbol.species](){ return Promise; } } var p = Promise.reject().finally(()=>FooPromise.reject()); assert.sameValue(p instanceof Promise,true); assert.sameValue(p instanceof FooPromise,false);"
theorem bothRejected : verdict src_bothRejected = "unhandled" := by kernel_rfl

private def src_renamed := "class FooPromise extends Promise { static get [Symbol.species](){ return Promise; } } var result = Promise.resolve().finally(()=>FooPromise.resolve()); assert.sameValue(result instanceof Promise,true); assert.sameValue(result instanceof FooPromise,false);"
theorem renamed : verdict src_renamed = "passed" := by kernel_rfl

private def src_multiple := "class FooPromise extends Promise { static get [Symbol.species](){ return Promise; } } var p = Promise.resolve().finally(()=>FooPromise.resolve()); assert.sameValue(p instanceof Promise,true); assert.sameValue(p instanceof FooPromise,false); assert.sameValue(p instanceof Promise,true,'same');"
theorem multiple : verdict src_multiple = "passed" := by kernel_rfl

private def src_onlyDerived := "class FooPromise extends Promise { static get [Symbol.species](){ return Promise; } } var p = Promise.resolve().finally(()=>FooPromise.resolve());  assert.sameValue(p instanceof FooPromise,false);"
theorem onlyDerived : verdict src_onlyDerived = "passed" := by kernel_rfl

private def src_wrongNative := "class FooPromise extends Promise { static get [Symbol.species](){ return Promise; } } var p = Promise.resolve().finally(()=>FooPromise.resolve()); assert.sameValue(p instanceof Promise,false); assert.sameValue(p instanceof FooPromise,false);"
theorem wrongNative : verdict src_wrongNative = "failed" := by kernel_rfl

private def src_wrongDerived := "class FooPromise extends Promise { static get [Symbol.species](){ return Promise; } } var p = Promise.resolve().finally(()=>FooPromise.resolve()); assert.sameValue(p instanceof Promise,true); assert.sameValue(p instanceof FooPromise,true);"
theorem wrongDerived : verdict src_wrongDerived = "failed" := by kernel_rfl

private def src_wrongBeforeLate := "class FooPromise extends Promise { static get [Symbol.species](){ return Promise; } } var p = Promise.reject().finally(()=>FooPromise.resolve()); assert.sameValue(p instanceof Promise,false); assert.sameValue(p instanceof FooPromise,false);"
theorem wrongBeforeLate : verdict src_wrongBeforeLate = "failed" := by kernel_rfl

private def src_badReturn := "class FooPromise extends Promise { static get [Symbol.species](){ return /*\n*/ Promise; } } var p = Promise.resolve().finally(()=>FooPromise.resolve()); assert.sameValue(p instanceof Promise,true); assert.sameValue(p instanceof FooPromise,false);"
theorem badReturn : verdict src_badReturn = "unsupported" := by kernel_rfl

private def src_badArrow := "class FooPromise extends Promise { static get [Symbol.species](){ return Promise; } } var p = Promise.resolve().finally(()\n=>FooPromise.resolve()); assert.sameValue(p instanceof Promise,true); assert.sameValue(p instanceof FooPromise,false);"
theorem badArrow : verdict src_badArrow = "unsupported" := by kernel_rfl

private def src_shadowed := "class FooPromise extends Promise { static get [Symbol.species](){ return Promise; } } var Promise = Promise.resolve().finally(()=>FooPromise.resolve()); assert.sameValue(Promise instanceof Promise,true); assert.sameValue(Promise instanceof FooPromise,false);"
theorem shadowed : verdict src_shadowed = "unsupported" := by kernel_rfl

private def src_badSuperclass := "class FooPromise extends Function { static get [Symbol.species](){ return Promise; } } var p = Promise.resolve().finally(()=>FooPromise.resolve()); assert.sameValue(p instanceof Promise,true); assert.sameValue(p instanceof FooPromise,false);"
theorem badSuperclass : verdict src_badSuperclass = "unsupported" := by kernel_rfl

private def src_badGetter := "class FooPromise extends Promise { static get [Symbol.species](){ return this; } } var p = Promise.resolve().finally(()=>FooPromise.resolve()); assert.sameValue(p instanceof Promise,true); assert.sameValue(p instanceof FooPromise,false);"
theorem badGetter : verdict src_badGetter = "unsupported" := by kernel_rfl

private def src_noGetter := "class FooPromise extends Promise {  } var p = Promise.resolve().finally(()=>FooPromise.resolve()); assert.sameValue(p instanceof Promise,true); assert.sameValue(p instanceof FooPromise,false);"
theorem noGetter : verdict src_noGetter = "unsupported" := by kernel_rfl

private def src_wrongKey := "class FooPromise extends Promise { static get [Symbol.iterator](){ return Promise; } } var p = Promise.resolve().finally(()=>FooPromise.resolve()); assert.sameValue(p instanceof Promise,true); assert.sameValue(p instanceof FooPromise,false);"
theorem wrongKey : verdict src_wrongKey = "unsupported" := by kernel_rfl

private def src_ownClass := "class FooPromise extends Promise { static get [Symbol.species](){ return Promise; } } var p = Promise.resolve().finally(()=>Promise.resolve()); assert.sameValue(p instanceof Promise,true); assert.sameValue(p instanceof FooPromise,false);"
theorem ownClass : verdict src_ownClass = "unsupported" := by kernel_rfl

private def src_wrongSubject := "class FooPromise extends Promise { static get [Symbol.species](){ return Promise; } } var p = Promise.resolve().finally(()=>FooPromise.resolve()); assert.sameValue(q instanceof Promise,true); assert.sameValue(p instanceof FooPromise,false);"
theorem wrongSubject : verdict src_wrongSubject = "unsupported" := by kernel_rfl

private def src_noAssertions := "class FooPromise extends Promise { static get [Symbol.species](){ return Promise; } } var p = Promise.resolve().finally(()=>FooPromise.resolve());"
theorem noAssertions : verdict src_noAssertions = "unsupported" := by kernel_rfl

private def src_misleadingComment := "class FooPromise extends Promise { static get [Symbol.species](){ return Promise; } } var p = Promise.resolve().finally(()=>FooPromise.resolve()); assert.sameValue(p instanceof Promise,true); assert.sameValue(p instanceof FooPromise,false); /*"
theorem misleadingComment : verdict src_misleadingComment = "unsupported" := by kernel_rfl

private def src_trailing := "class FooPromise extends Promise { static get [Symbol.species](){ return Promise; } } var p = Promise.resolve().finally(()=>FooPromise.resolve()); assert.sameValue(p instanceof Promise,true); assert.sameValue(p instanceof FooPromise,false); undefined;"
theorem trailing : verdict src_trailing = "unsupported" := by kernel_rfl

private def src_normalSiblings := "var job = new Promise(function(send){ send(); }); var good=0; var bad=0; job.then(function(){good += 1;},function(){bad += 1;}); job.then(function(){ if(good !== 1){ $DONE('bad good'); return; } if(bad !== 0){ $DONE('bad bad'); return; } $DONE(); },function(){ $DONE('wrong'); });"
theorem normalSiblings : verdict src_normalSiblings = "asyncClean" := by kernel_rfl

private def src_rejectSiblings := "var job = new Promise(function(_,cancel){ cancel(); }); var good=0; var bad=0; job.then(function(){good += 1;},function(){bad += 1;}); job.then(function(){ $DONE('wrong'); },function(){ if(good !== 0){ $DONE('bad good'); return; } if(bad !== 1){ $DONE('bad bad'); return; } $DONE(); });"
theorem rejectSiblings : verdict src_rejectSiblings = "asyncClean" := by kernel_rfl

private def src_firstThrown := "var job = new Promise(function(send){ send(); }); var good=0; var bad=0; job.then(function(){good += 1; throw new Error();},function(){bad += 1;}); job.then(function(){ if(good !== 1){ $DONE('bad good'); return; } if(bad !== 0){ $DONE('bad bad'); return; } $DONE(); },function(){ $DONE('wrong'); });"
theorem firstThrown : verdict src_firstThrown = "asyncUnhandled" := by kernel_rfl

private def src_secondThrown := "var job = new Promise(function(_,cancel){ cancel(); }); var good=0; var bad=0; job.then(function(){good += 1;},function(){bad += 1; throw new Error();}); job.then(function(){ $DONE('wrong'); },function(){ if(good !== 0){ $DONE('bad good'); return; } if(bad !== 1){ $DONE('bad bad'); return; } $DONE(); });"
theorem secondThrown : verdict src_secondThrown = "asyncUnhandled" := by kernel_rfl

private def src_otherAlsoThrows := "var job = new Promise(function(send){ send(); }); var good=0; var bad=0; job.then(function(){good += 1; throw new Error();},function(){bad += 1; throw new Error();}); job.then(function(){ if(good !== 1){ $DONE('bad good'); return; } if(bad !== 0){ $DONE('bad bad'); return; } $DONE(); },function(){ $DONE('wrong'); });"
theorem otherAlsoThrows : verdict src_otherAlsoThrows = "asyncUnhandled" := by kernel_rfl

private def src_wrongCounter := "var job = new Promise(function(send){ send(); }); var good=0; var bad=0; job.then(function(){bad += 1; throw new Error();},function(){good += 1;}); job.then(function(){ if(good !== 1){ $DONE('bad good'); return; } if(bad !== 0){ $DONE('bad bad'); return; } $DONE(); },function(){ $DONE('wrong'); });"
theorem wrongCounter : verdict src_wrongCounter = "failed" := by kernel_rfl

private def src_wrongRejection := "var job = new Promise(function(_,cancel){ cancel(); }); var good=0; var bad=0; job.then(function(){bad += 1;},function(){good += 1; throw new Error();}); job.then(function(){ $DONE('wrong'); },function(){ if(good !== 0){ $DONE('bad good'); return; } if(bad !== 1){ $DONE('bad bad'); return; } $DONE(); });"
theorem wrongRejection : verdict src_wrongRejection = "failed" := by kernel_rfl

private def src_wrongCheck := "var job = new Promise(function(send){ send(); }); var good=0; var bad=0; job.then(function(){good += 1; throw new Error();},function(){bad += 1;}); job.then(function(){ if(good !== 0){ $DONE('bad good'); return; } if(bad !== 0){ $DONE('bad bad'); return; } $DONE(); },function(){ $DONE('wrong'); });"
theorem wrongCheck : verdict src_wrongCheck = "failed" := by kernel_rfl

private def src_wrongCheckOnly := "var job = new Promise(function(send){ send(); }); var good=0; var bad=0; job.then(function(){good += 1;},function(){bad += 1;}); job.then(function(){ if(good !== 1){ $DONE('bad good'); return; } if(bad !== 1){ $DONE('bad bad'); return; } $DONE(); },function(){ $DONE('wrong'); });"
theorem wrongCheckOnly : verdict src_wrongCheckOnly = "failed" := by kernel_rfl

private def src_badBoth := "var job = new Promise(function(send){ send(); }); var good=0; var bad=0; job.then(function(){good += 1; throw new Error();},function(){bad += 1;}); job.then(function(){ if(good !== 7){ $DONE('bad good'); return; } if(bad !== 3){ $DONE('bad bad'); return; } $DONE(); },function(){ $DONE('wrong'); });"
theorem badBoth : verdict src_badBoth = "failed" := by kernel_rfl

private def src_message := "var job = new Promise(function(send){ send(); }); var good=0; var bad=0; job.then(function(){good += 1; throw new Error();},function(){bad += 1;}); job.then(function(){ if(good !== 1){ $DONE('bad good'); return; } if(bad !== 0){ $DONE('bad bad'); return; } $DONE('unexpected'); },function(){ $DONE('wrong'); });"
theorem message : verdict src_message = "unsupported" := by kernel_rfl

private def src_noReturn := "var job = new Promise(function(send){ send(); }); var good=0; var bad=0; job.then(function(){good += 1; throw new Error();},function(){bad += 1;}); job.then(function(){ if(good !== 1){ $DONE('bad good'); } if(bad !== 0){ $DONE('bad bad'); return; } $DONE(); },function(){ $DONE('wrong'); });"
theorem noReturn : verdict src_noReturn = "unsupported" := by kernel_rfl

private def src_badThrow := "var job = new Promise(function(send){ send(); }); var good=0; var bad=0; job.then(function(){good += 1; throw /*\n*/ new Error();},function(){bad += 1;}); job.then(function(){ if(good !== 1){ $DONE('bad good'); return; } if(bad !== 0){ $DONE('bad bad'); return; } $DONE(); },function(){ $DONE('wrong'); });"
theorem badThrow : verdict src_badThrow = "unsupported" := by kernel_rfl

private def src_badError := "var job = new Promise(function(send){ send(); }); var good=0; var bad=0; job.then(function(){good += 1; throw new Test262Error();},function(){bad += 1;}); job.then(function(){ if(good !== 1){ $DONE('bad good'); return; } if(bad !== 0){ $DONE('bad bad'); return; } $DONE(); },function(){ $DONE('wrong'); });"
theorem badError : verdict src_badError = "unsupported" := by kernel_rfl

private def src_counterAlias := "var job = new Promise(function(send){ send(); }); var bad=0; var bad=0; job.then(function(){bad += 1; throw new Error();},function(){bad += 1;}); job.then(function(){ if(bad !== 1){ $DONE('bad bad'); return; } if(bad !== 0){ $DONE('bad bad'); return; } $DONE(); },function(){ $DONE('wrong'); });"
theorem counterAlias : verdict src_counterAlias = "unsupported" := by kernel_rfl

private def src_promiseAlias := "var job = new Promise(function(send){ send(); }); var job=0; var bad=0; job.then(function(){job += 1; throw new Error();},function(){bad += 1;}); job.then(function(){ if(job !== 1){ $DONE('bad job'); return; } if(bad !== 0){ $DONE('bad bad'); return; } $DONE(); },function(){ $DONE('wrong'); });"
theorem promiseAlias : verdict src_promiseAlias = "unsupported" := by kernel_rfl

private def src_barePromise := "var job = new Promise(function(send){ send(); }); var good=0; var bad=0; other.then(function(){good += 1; throw new Error();},function(){bad += 1;}); job.then(function(){ if(good !== 1){ $DONE('bad good'); return; } if(bad !== 0){ $DONE('bad bad'); return; } $DONE(); },function(){ $DONE('wrong'); });"
theorem barePromise : verdict src_barePromise = "unsupported" := by kernel_rfl

private def src_redeclaration := "var job = new Promise(function(cancel,cancel){ cancel(); }); var good=0; var bad=0; job.then(function(){good += 1;},function(){bad += 1; throw new Error();}); job.then(function(){ $DONE('wrong'); },function(){ if(good !== 0){ $DONE('bad good'); return; } if(bad !== 1){ $DONE('bad bad'); return; } $DONE(); });"
theorem redeclaration : verdict src_redeclaration = "unsupported" := by kernel_rfl

private def src_freeCall := "var job = new Promise(function(_,cancel){ send(); }); var good=0; var bad=0; job.then(function(){good += 1;},function(){bad += 1; throw new Error();}); job.then(function(){ $DONE('wrong'); },function(){ if(good !== 0){ $DONE('bad good'); return; } if(bad !== 1){ $DONE('bad bad'); return; } $DONE(); });"
theorem freeCall : verdict src_freeCall = "unsupported" := by kernel_rfl

private def src_extraCall := "var job = new Promise(function(send){ send(); send(); }); var good=0; var bad=0; job.then(function(){good += 1; throw new Error();},function(){bad += 1;}); job.then(function(){ if(good !== 1){ $DONE('bad good'); return; } if(bad !== 0){ $DONE('bad bad'); return; } $DONE(); },function(){ $DONE('wrong'); });"
theorem extraCall : verdict src_extraCall = "unsupported" := by kernel_rfl

private def src_emptySignal := "var job = new Promise(function(send){ send(); }); var good=0; var bad=0; job.then(function(){good += 1; throw new Error();},function(){bad += 1;}); job.then(function(){ if(good !== 1){ $DONE(''); return; } if(bad !== 0){ $DONE('bad bad'); return; } $DONE(); },function(){ $DONE('wrong'); });"
theorem emptySignal : verdict src_emptySignal = "unsupported" := by kernel_rfl

private def src_secondSignal := "var job = new Promise(function(send){ send(); }); var good=0; var bad=0; job.then(function(){good += 1; throw new Error();},function(){bad += 1;}); job.then(function(){ if(good !== 1){ $DONE('bad good'); return; } if(bad !== 0){ $DONE('bad bad'); return; } $DONE(); $DONE(); },function(){ $DONE('wrong'); });"
theorem secondSignal : verdict src_secondSignal = "unsupported" := by kernel_rfl

private def src_missing := "var job = new Promise(function(send){ send(); }); var good=0; var bad=0; job.then(function(){good += 1; throw new Error();},function(){bad += 1;}); job.then(function(){ if(good !== 1){ $DONE('bad good'); return; } if(bad !== 0){ $DONE('bad bad'); return; }  },function(){ $DONE('wrong'); });"
theorem missing : verdict src_missing = "unsupported" := by kernel_rfl

private def src_ambiguous := "var job = new Promise(function(send){ send(); }); var good=0; var bad=0; job.then(function(){good += 1; throw new Error();},function(){bad += 1;}); job.then(function(){ if(good ! == 1){ $DONE('bad good'); return; } if(bad !== 0){ $DONE('bad bad'); return; } $DONE(); },function(){ $DONE('wrong'); });"
theorem ambiguous : verdict src_ambiguous = "unsupported" := by kernel_rfl

private def src_wrongIncrement := "var job = new Promise(function(send){ send(); }); var good=0; var bad=0; job.then(function(){good += 2; throw new Error();},function(){bad += 1;}); job.then(function(){ if(good !== 1){ $DONE('bad good'); return; } if(bad !== 0){ $DONE('bad bad'); return; } $DONE(); },function(){ $DONE('wrong'); });"
theorem wrongIncrement : verdict src_wrongIncrement = "unsupported" := by kernel_rfl

private def src_unboundGlobal := "var job = new Promise(function(send){ send(); }); var good=0; var bad=0; job.then(function(){absent += 1; throw new Error();},function(){bad += 1;}); job.then(function(){ if(good !== 1){ $DONE('bad good'); return; } if(bad !== 0){ $DONE('bad bad'); return; } $DONE(); },function(){ $DONE('wrong'); });"
theorem unboundGlobal : verdict src_unboundGlobal = "unsupported" := by kernel_rfl

private def src_unsupportedCounter := "var job = new Promise(function(send){ send(); }); var assert=0; var bad=0; job.then(function(){assert += 1; throw new Error();},function(){bad += 1;}); job.then(function(){ if(assert !== 1){ $DONE('bad assert'); return; } if(bad !== 0){ $DONE('bad bad'); return; } $DONE(); },function(){ $DONE('wrong'); });"
theorem unsupportedCounter : verdict src_unsupportedCounter = "unsupported" := by kernel_rfl

private def src_trailingAsync := "var job = new Promise(function(_,cancel){ cancel(); }); var good=0; var bad=0; job.then(function(){good += 1;},function(){bad += 1; throw new Error();}); job.then(function(){ $DONE('wrong'); },function(){ if(good !== 0){ $DONE('bad good'); return; } if(bad !== 1){ $DONE('bad bad'); return; } $DONE(); });job;"
theorem trailingAsync : verdict src_trailingAsync = "unsupported" := by kernel_rfl

end JsProof.Test262.PromiseTail.Tests

#print axioms JsProof.Test262.PromiseTail.Tokens
#print axioms JsProof.Test262.PromiseTail.Reader
#print axioms JsProof.Test262.PromiseTail.lexAll
#print axioms JsProof.Test262.PromiseTail.InstanceCheck
#print axioms JsProof.Test262.PromiseTail.Increment
#print axioms JsProof.Test262.PromiseTail.Guarded
#print axioms JsProof.Test262.PromiseTail.Notice
#print axioms JsProof.Test262.PromiseTail.Siblings
#print axioms JsProof.Test262.PromiseTail.File
#print axioms JsProof.Test262.PromiseTail.File.asynchronous
#print axioms JsProof.Test262.PromiseTail.File.initial
#print axioms JsProof.Test262.PromiseTail.Counts
#print axioms JsProof.Test262.PromiseTail.Counts.read
#print axioms JsProof.Test262.PromiseTail.Counts.bump
#print axioms JsProof.Test262.PromiseTail.checkCounts
#print axioms JsProof.Test262.PromiseTail.Notice.signal
#print axioms JsProof.Test262.PromiseTail.Visit
#print axioms JsProof.Test262.PromiseTail.State
#print axioms JsProof.Test262.PromiseTail.State.world
#print axioms JsProof.Test262.PromiseTail.State.withCore
#print axioms JsProof.Test262.PromiseTail.count_effect
#print axioms JsProof.Test262.PromiseTail.guardsHold
#print axioms JsProof.Test262.PromiseTail.guarded_iff
#print axioms JsProof.Test262.PromiseTail.layout
#print axioms JsProof.Test262.PromiseTail.exampleNode
#print axioms JsProof.Test262.PromiseTail.instanceOf
#print axioms JsProof.Test262.PromiseTail.readSpecies
#print axioms JsProof.Test262.PromiseTail.asFamily
#print axioms JsProof.Test262.PromiseTail.owner
#print axioms JsProof.Test262.PromiseTail.species
#print axioms JsProof.Test262.PromiseTail.native_species
#print axioms JsProof.Test262.PromiseTail.derived_species
#print axioms JsProof.Test262.PromiseTail.lookupSpecies
#print axioms JsProof.Test262.PromiseTail.lookup_result
#print axioms JsProof.Test262.PromiseTail.Subscription
#print axioms JsProof.Test262.PromiseTail.Subscription.route
#print axioms JsProof.Test262.PromiseTail.Subscription.encode
#print axioms JsProof.Test262.PromiseTail.Subscription.mark
#print axioms JsProof.Test262.PromiseTail.register
#print axioms JsProof.Test262.PromiseTail.resolveFrom
#print axioms JsProof.Test262.PromiseTail.reuse
#print axioms JsProof.Test262.PromiseTail.crossing
#print axioms JsProof.Test262.PromiseTail.asserted
#print axioms JsProof.Test262.PromiseTail.start
#print axioms JsProof.Test262.PromiseTail.File.cause
#print axioms JsProof.Test262.PromiseTail.File.launch
#print axioms JsProof.Test262.PromiseTail.cleanup
#print axioms JsProof.Test262.PromiseTail.assimilate
#print axioms JsProof.Test262.PromiseTail.recover
#print axioms JsProof.Test262.PromiseTail.bumped
#print axioms JsProof.Test262.PromiseTail.throw_effect
#print axioms JsProof.Test262.PromiseTail.respond
#print axioms JsProof.Test262.PromiseTail.observe
#print axioms JsProof.Test262.PromiseTail.Siblings.action
#print axioms JsProof.Test262.PromiseTail.Siblings.observation
#print axioms JsProof.Test262.PromiseTail.sibling
#print axioms JsProof.Test262.PromiseTail.Action
#print axioms JsProof.Test262.PromiseTail.decode
#print axioms JsProof.Test262.PromiseTail.dispatch
#print axioms JsProof.Test262.PromiseTail.File.withoutTests
#print axioms JsProof.Test262.PromiseTail.handle
#print axioms JsProof.Test262.PromiseTail.pop
#print axioms JsProof.Test262.PromiseTail.File.engine
#print axioms JsProof.Test262.PromiseTail.register_segment
#print axioms JsProof.Test262.PromiseTail.resolve_segment
#print axioms JsProof.Test262.PromiseTail.cleanup_segment
#print axioms JsProof.Test262.PromiseTail.assimilate_segment
#print axioms JsProof.Test262.PromiseTail.bumped_segment
#print axioms JsProof.Test262.PromiseTail.respond_segment
#print axioms JsProof.Test262.PromiseTail.observe_segment
#print axioms JsProof.Test262.PromiseTail.sibling_segment
#print axioms JsProof.Test262.PromiseTail.dispatch_segment
#print axioms JsProof.Test262.PromiseTail.handle_segment
#print axioms JsProof.Test262.PromiseTail.job_effects
#print axioms JsProof.Test262.PromiseTail.job_promises
#print axioms JsProof.Test262.PromiseTail.settled
#print axioms JsProof.Test262.PromiseTail.Step
#print axioms JsProof.Test262.PromiseTail.label
#print axioms JsProof.Test262.PromiseTail.File.order
#print axioms JsProof.Test262.PromiseTail.walk
#print axioms JsProof.Test262.PromiseTail.walk_iff
#print axioms JsProof.Test262.PromiseTail.File.run
#print axioms JsProof.Test262.PromiseTail.File.Execution
#print axioms JsProof.Test262.PromiseTail.File.run_iff
#print axioms JsProof.Test262.PromiseTail.File.Execution.unique
#print axioms JsProof.Test262.PromiseTail.File.Execution.budget
#print axioms JsProof.Test262.PromiseTail.Summary
#print axioms JsProof.Test262.PromiseTail.State.settled
#print axioms JsProof.Test262.PromiseTail.State.summary
#print axioms JsProof.Test262.PromiseTail.File.after
#print axioms JsProof.Test262.PromiseTail.sourceVisits
#print axioms JsProof.Test262.PromiseTail.cleanupVisits
#print axioms JsProof.Test262.PromiseTail.File.expected
#print axioms JsProof.Test262.PromiseTail.File.verify
#print axioms JsProof.Test262.PromiseTail.File.check
#print axioms JsProof.Test262.PromiseTail.File.diagnostic
#print axioms JsProof.Test262.PromiseTail.File.Result
#print axioms JsProof.Test262.PromiseTail.File.verify_iff
#print axioms JsProof.Test262.PromiseTail.File.Result.exclusive
#print axioms JsProof.Test262.PromiseTail.File.Result.effects
#print axioms JsProof.Test262.PromiseTail.File.Result.checkpoint
#print axioms JsProof.Test262.PromiseTail.File.Result.child
#print axioms JsProof.Test262.PromiseTail.agrees
#print axioms JsProof.Test262.PromiseTail.native_claims
#print axioms JsProof.Test262.PromiseTail.entry
#print axioms JsProof.Test262.PromiseTail.initial_checkpoint
#print axioms JsProof.Test262.PromiseTail.cleanup_launch
#print axioms JsProof.Test262.PromiseTail.cleanup_matrix
#print axioms JsProof.Test262.PromiseTail.cleanup_exact
#print axioms JsProof.Test262.PromiseTail.cleanup_visits
#print axioms JsProof.Test262.PromiseTail.firstSibling
#print axioms JsProof.Test262.PromiseTail.siblingView
#print axioms JsProof.Test262.PromiseTail.expectedView
#print axioms JsProof.Test262.PromiseTail.first_effect
#print axioms JsProof.Test262.PromiseTail.second_after_error
#print axioms JsProof.Test262.PromiseTail.Read.settled
#print axioms JsProof.Test262.PromiseTail.Read.bool
#print axioms JsProof.Test262.PromiseTail.Read.constructor
#print axioms JsProof.Test262.PromiseTail.Read.instanceCheck
#print axioms JsProof.Test262.PromiseTail.Read.instances
#print axioms JsProof.Test262.PromiseTail.Read.cleanup
#print axioms JsProof.Test262.PromiseTail.Read.Names
#print axioms JsProof.Test262.PromiseTail.Read.declaration
#print axioms JsProof.Test262.PromiseTail.Read.executor
#print axioms JsProof.Test262.PromiseTail.Read.zero
#print axioms JsProof.Test262.PromiseTail.Read.names
#print axioms JsProof.Test262.PromiseTail.Read.counter
#print axioms JsProof.Test262.PromiseTail.Read.enter
#print axioms JsProof.Test262.PromiseTail.Read.increment
#print axioms JsProof.Test262.PromiseTail.Read.complaint
#print axioms JsProof.Test262.PromiseTail.Read.condition
#print axioms JsProof.Test262.PromiseTail.Read.conditions
#print axioms JsProof.Test262.PromiseTail.Read.notice
#print axioms JsProof.Test262.PromiseTail.Read.pair
#print axioms JsProof.Test262.PromiseTail.Read.siblings
#print axioms JsProof.Test262.PromiseTail.parse
#print axioms JsProof.Test262.PromiseTail.Verified
#print axioms JsProof.Test262.PromiseTail.Pass
#print axioms JsProof.Test262.PromiseTail.Diagnostic
#print axioms JsProof.Test262.PromiseTail.verified
#print axioms JsProof.Test262.PromiseTail.pass
#print axioms JsProof.Test262.PromiseTail.diagnose
#print axioms JsProof.Test262.PromiseTail.Verified.checked
#print axioms JsProof.Test262.PromiseTail.Pass.completed
#print axioms JsProof.Test262.PromiseTail.Diagnostic.evidence
#print axioms JsProof.Test262.PromiseTail.Tests.base
#print axioms JsProof.Test262.PromiseTail.Tests.initialRejected
#print axioms JsProof.Test262.PromiseTail.Tests.cleanupRejected
#print axioms JsProof.Test262.PromiseTail.Tests.bothRejected
#print axioms JsProof.Test262.PromiseTail.Tests.renamed
#print axioms JsProof.Test262.PromiseTail.Tests.multiple
#print axioms JsProof.Test262.PromiseTail.Tests.onlyDerived
#print axioms JsProof.Test262.PromiseTail.Tests.wrongNative
#print axioms JsProof.Test262.PromiseTail.Tests.wrongDerived
#print axioms JsProof.Test262.PromiseTail.Tests.wrongBeforeLate
#print axioms JsProof.Test262.PromiseTail.Tests.badReturn
#print axioms JsProof.Test262.PromiseTail.Tests.badArrow
#print axioms JsProof.Test262.PromiseTail.Tests.shadowed
#print axioms JsProof.Test262.PromiseTail.Tests.badSuperclass
#print axioms JsProof.Test262.PromiseTail.Tests.badGetter
#print axioms JsProof.Test262.PromiseTail.Tests.noGetter
#print axioms JsProof.Test262.PromiseTail.Tests.wrongKey
#print axioms JsProof.Test262.PromiseTail.Tests.ownClass
#print axioms JsProof.Test262.PromiseTail.Tests.wrongSubject
#print axioms JsProof.Test262.PromiseTail.Tests.noAssertions
#print axioms JsProof.Test262.PromiseTail.Tests.misleadingComment
#print axioms JsProof.Test262.PromiseTail.Tests.trailing
#print axioms JsProof.Test262.PromiseTail.Tests.normalSiblings
#print axioms JsProof.Test262.PromiseTail.Tests.rejectSiblings
#print axioms JsProof.Test262.PromiseTail.Tests.firstThrown
#print axioms JsProof.Test262.PromiseTail.Tests.secondThrown
#print axioms JsProof.Test262.PromiseTail.Tests.otherAlsoThrows
#print axioms JsProof.Test262.PromiseTail.Tests.wrongCounter
#print axioms JsProof.Test262.PromiseTail.Tests.wrongRejection
#print axioms JsProof.Test262.PromiseTail.Tests.wrongCheck
#print axioms JsProof.Test262.PromiseTail.Tests.wrongCheckOnly
#print axioms JsProof.Test262.PromiseTail.Tests.badBoth
#print axioms JsProof.Test262.PromiseTail.Tests.message
#print axioms JsProof.Test262.PromiseTail.Tests.noReturn
#print axioms JsProof.Test262.PromiseTail.Tests.badThrow
#print axioms JsProof.Test262.PromiseTail.Tests.badError
#print axioms JsProof.Test262.PromiseTail.Tests.counterAlias
#print axioms JsProof.Test262.PromiseTail.Tests.promiseAlias
#print axioms JsProof.Test262.PromiseTail.Tests.barePromise
#print axioms JsProof.Test262.PromiseTail.Tests.redeclaration
#print axioms JsProof.Test262.PromiseTail.Tests.freeCall
#print axioms JsProof.Test262.PromiseTail.Tests.extraCall
#print axioms JsProof.Test262.PromiseTail.Tests.emptySignal
#print axioms JsProof.Test262.PromiseTail.Tests.secondSignal
#print axioms JsProof.Test262.PromiseTail.Tests.missing
#print axioms JsProof.Test262.PromiseTail.Tests.ambiguous
#print axioms JsProof.Test262.PromiseTail.Tests.wrongIncrement
#print axioms JsProof.Test262.PromiseTail.Tests.unboundGlobal
#print axioms JsProof.Test262.PromiseTail.Tests.unsupportedCounter
#print axioms JsProof.Test262.PromiseTail.Tests.trailingAsync
