import Test262Reflexivity
import Test262AsyncPromiseFinally
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncPromiseFinally.Tests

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

private def src_constructorCount := "var count=0;class FooPromise extends Promise{constructor(resolve,reject){count++;return super(resolve,reject);}}FooPromise.resolve().finally(()=>{}).then(()=>{assert.sameValue(count,7);}).then($DONE,$DONE);"
theorem constructorCount : verdict false src_constructorCount = "passed" := by kernel_rfl

private def src_offByOne := "var count=0;class FooPromise extends Promise{constructor(resolve,reject){count++;return super(resolve,reject);}}FooPromise.resolve().finally(()=>{}).then(()=>{assert.sameValue(count,6);}).then($DONE,$DONE);"
theorem offByOne : verdict false src_offByOne = "failed" := by kernel_rfl

private def src_beforePostfix := "var count=0;class FooPromise extends Promise{constructor(resolve,reject){count/*\n*/++;return super(resolve,reject);}}FooPromise.resolve().finally(()=>{}).then(()=>{assert.sameValue(count,7);}).then($DONE,$DONE);"
theorem beforePostfix : verdict false src_beforePostfix = "unsupported" := by kernel_rfl

private def src_afterReturn := "var count=0;class FooPromise extends Promise{constructor(resolve,reject){count++;return\nsuper(resolve,reject);}}FooPromise.resolve().finally(()=>{}).then(()=>{assert.sameValue(count,7);}).then($DONE,$DONE);"
theorem afterReturn : verdict false src_afterReturn = "unsupported" := by kernel_rfl

private def src_beforeArrow := "var count=0;class FooPromise extends Promise{constructor(resolve,reject){count++;return super(resolve,reject);}}FooPromise.resolve().finally(()\n=>{}).then(()=>{assert.sameValue(count,7);}).then($DONE,$DONE);"
theorem beforeArrow : verdict false src_beforeArrow = "unsupported" := by kernel_rfl

private def src_overridingSpecies := "var count=0;class FooPromise extends Promise{static get [Symbol.species](){return Promise;}constructor(resolve,reject){count++;return super(resolve,reject);}}FooPromise.resolve().finally(()=>{}).then(()=>{assert.sameValue(count,7);}).then($DONE,$DONE);"
theorem overridingSpecies : verdict false src_overridingSpecies = "unsupported" := by kernel_rfl

private def src_injectedArgument := "var count=0;class FooPromise extends Promise{constructor(resolve,reject){count++;return super(reject,reject);}}FooPromise.resolve().finally(()=>{}).then(()=>{assert.sameValue(count,7);}).then($DONE,$DONE);"
theorem injectedArgument : verdict false src_injectedArgument = "unsupported" := by kernel_rfl

private def src_reuseZero := "class MyPromise extends Promise{}var mp1Value={};var mp1=MyPromise.resolve(mp1Value);var mp2=MyPromise.resolve(0);var thenCalls=[];var then=Promise.prototype.then;Promise.prototype.then=function(resolve,reject){thenCalls.push({promise:this,resolve,reject});return then.call(this,resolve,reject);};mp1.finally(()=>mp2).then(()=>{assert.sameValue(thenCalls.length,5);var mp2Calls=thenCalls.filter(c=>c.promise===mp2);assert.sameValue(mp2Calls.length,1);assert.sameValue(mp2Calls[0].reject,undefined);assert.sameValue(mp2Calls[0].resolve(),mp1Value);}).then($DONE,$DONE);"
theorem reuseZero : verdict false src_reuseZero = "passed" := by kernel_rfl

private def src_missedRegistration := "class MyPromise extends Promise{}var mp1Value={};var mp1=MyPromise.resolve(mp1Value);var mp2=MyPromise.resolve(0);var thenCalls=[];var then=Promise.prototype.then;Promise.prototype.then=function(resolve,reject){thenCalls.push({promise:this,resolve,reject});return then.call(this,resolve,reject);};mp1.finally(()=>mp2).then(()=>{assert.sameValue(thenCalls.length,4);var mp2Calls=thenCalls.filter(c=>c.promise===mp2);assert.sameValue(mp2Calls.length,1);assert.sameValue(mp2Calls[0].reject,undefined);assert.sameValue(mp2Calls[0].resolve(),mp1Value);}).then($DONE,$DONE);"
theorem missedRegistration : verdict false src_missedRegistration = "failed" := by kernel_rfl

private def src_notUnique := "class MyPromise extends Promise{}var mp1Value={};var mp1=MyPromise.resolve(mp1Value);var mp2=MyPromise.resolve(0);var thenCalls=[];var then=Promise.prototype.then;Promise.prototype.then=function(resolve,reject){thenCalls.push({promise:this,resolve,reject});return then.call(this,resolve,reject);};mp1.finally(()=>mp2).then(()=>{assert.sameValue(thenCalls.length,5);var mp2Calls=thenCalls.filter(c=>c.promise===mp2);assert.sameValue(mp2Calls.length,2);assert.sameValue(mp2Calls[0].reject,undefined);assert.sameValue(mp2Calls[0].resolve(),mp1Value);}).then($DONE,$DONE);"
theorem notUnique : verdict false src_notUnique = "failed" := by kernel_rfl

private def src_badIndex := "class MyPromise extends Promise{}var mp1Value={};var mp1=MyPromise.resolve(mp1Value);var mp2=MyPromise.resolve(0);var thenCalls=[];var then=Promise.prototype.then;Promise.prototype.then=function(resolve,reject){thenCalls.push({promise:this,resolve,reject});return then.call(this,resolve,reject);};mp1.finally(()=>mp2).then(()=>{assert.sameValue(thenCalls.length,5);var mp2Calls=thenCalls.filter(c=>c.promise===mp2);assert.sameValue(mp2Calls.length,1);assert.sameValue(mp2Calls[1].reject,undefined);assert.sameValue(mp2Calls[1].resolve(),mp1Value);}).then($DONE,$DONE);"
theorem badIndex : verdict false src_badIndex = "failed" := by kernel_rfl

private def src_differentIndex := "class MyPromise extends Promise{}var mp1Value={};var mp1=MyPromise.resolve(mp1Value);var mp2=MyPromise.resolve(0);var thenCalls=[];var then=Promise.prototype.then;Promise.prototype.then=function(resolve,reject){thenCalls.push({promise:this,resolve,reject});return then.call(this,resolve,reject);};mp1.finally(()=>mp2).then(()=>{assert.sameValue(thenCalls.length,5);var mp2Calls=thenCalls.filter(c=>c.promise===mp2);assert.sameValue(mp2Calls.length,1);assert.sameValue(mp2Calls[0].reject,undefined);assert.sameValue(mp2Calls[1].resolve(),mp1Value);}).then($DONE,$DONE);"
theorem differentIndex : verdict false src_differentIndex = "unsupported" := by kernel_rfl

private def src_wrongIdentity := "class MyPromise extends Promise{}var mp1Value={};var mp1=MyPromise.resolve(mp1Value);var mp2=MyPromise.resolve(0);var thenCalls=[];var then=Promise.prototype.then;Promise.prototype.then=function(resolve,reject){thenCalls.push({promise:this,resolve,reject});return then.call(this,resolve,reject);};mp1.finally(()=>mp1).then(()=>{assert.sameValue(thenCalls.length,5);var mp2Calls=thenCalls.filter(c=>c.promise===mp2);assert.sameValue(mp2Calls.length,1);assert.sameValue(mp2Calls[0].reject,undefined);assert.sameValue(mp2Calls[0].resolve(),mp1Value);}).then($DONE,$DONE);"
theorem wrongIdentity : verdict false src_wrongIdentity = "unsupported" := by kernel_rfl

private def src_wrongReceiver := "class MyPromise extends Promise{}var mp1Value={};var mp1=MyPromise.resolve(mp1Value);var mp2=MyPromise.resolve(0);var thenCalls=[];var then=Promise.prototype.then;Promise.prototype.then=function(resolve,reject){thenCalls.push({promise:this,resolve,reject});return then.call(mp2,resolve,reject);};mp1.finally(()=>mp2).then(()=>{assert.sameValue(thenCalls.length,5);var mp2Calls=thenCalls.filter(c=>c.promise===mp2);assert.sameValue(mp2Calls.length,1);assert.sameValue(mp2Calls[0].reject,undefined);assert.sameValue(mp2Calls[0].resolve(),mp1Value);}).then($DONE,$DONE);"
theorem wrongReceiver : verdict false src_wrongReceiver = "unsupported" := by kernel_rfl

private def src_noReturn := "class MyPromise extends Promise{}var mp1Value={};var mp1=MyPromise.resolve(mp1Value);var mp2=MyPromise.resolve(0);var thenCalls=[];var then=Promise.prototype.then;Promise.prototype.then=function(resolve,reject){thenCalls.push({promise:this,resolve,reject});return\nthen.call(this,resolve,reject);};mp1.finally(()=>mp2).then(()=>{assert.sameValue(thenCalls.length,5);var mp2Calls=thenCalls.filter(c=>c.promise===mp2);assert.sameValue(mp2Calls.length,1);assert.sameValue(mp2Calls[0].reject,undefined);assert.sameValue(mp2Calls[0].resolve(),mp1Value);}).then($DONE,$DONE);"
theorem noReturn : verdict false src_noReturn = "unsupported" := by kernel_rfl

private def src_invertedFilter := "class MyPromise extends Promise{}var mp1Value={};var mp1=MyPromise.resolve(mp1Value);var mp2=MyPromise.resolve(0);var thenCalls=[];var then=Promise.prototype.then;Promise.prototype.then=function(resolve,reject){thenCalls.push({promise:this,resolve,reject});return then.call(this,resolve,reject);};mp1.finally(()=>mp2).then(()=>{assert.sameValue(thenCalls.length,5);var mp2Calls=thenCalls.filter(c=>c.promise!==mp2);assert.sameValue(mp2Calls.length,1);assert.sameValue(mp2Calls[0].reject,undefined);assert.sameValue(mp2Calls[0].resolve(),mp1Value);}).then($DONE,$DONE);"
theorem invertedFilter : verdict false src_invertedFilter = "unsupported" := by kernel_rfl

private def src_safeInteger := "Promise.resolve(9007199254740991).then(function(){return Promise.resolve();}).then($DONE,$DONE);var then=Promise.prototype.then;Promise.prototype.then=function(resolve,reject){assert.sameValue(isConstructor(resolve),false);assert.throws(TypeError,()=>{new resolve();});assert.sameValue(resolve.length,1);assert.sameValue(resolve.name,'');return then.call(this,resolve,reject);};"
theorem safeInteger : verdict true src_safeInteger = "passed" := by kernel_rfl

private def src_badResolverLength := "Promise.resolve(9007199254740991).then(function(){return Promise.resolve();}).then($DONE,$DONE);var then=Promise.prototype.then;Promise.prototype.then=function(resolve,reject){assert.sameValue(isConstructor(resolve),false);assert.throws(TypeError,()=>{new resolve();});assert.sameValue(resolve.length,2);assert.sameValue(resolve.name,'');return then.call(this,resolve,reject);};"
theorem badResolverLength : verdict true src_badResolverLength = "failed" := by kernel_rfl

private def src_badResolverName := "Promise.resolve(9007199254740991).then(function(){return Promise.resolve();}).then($DONE,$DONE);var then=Promise.prototype.then;Promise.prototype.then=function(resolve,reject){assert.sameValue(isConstructor(resolve),false);assert.throws(TypeError,()=>{new resolve();});assert.sameValue(resolve.length,1);assert.sameValue(resolve.name,'named');return then.call(this,resolve,reject);};"
theorem badResolverName : verdict true src_badResolverName = "failed" := by kernel_rfl

private def src_confusedCapability := "Promise.resolve(9007199254740991).then(function(){return Promise.resolve();}).then($DONE,$DONE);var then=Promise.prototype.then;Promise.prototype.then=function(resolve,reject){assert.sameValue(isConstructor(resolve),false);assert.throws(TypeError,()=>{new reject();});assert.sameValue(resolve.length,1);assert.sameValue(resolve.name,'');return then.call(this,resolve,reject);};"
theorem confusedCapability : verdict true src_confusedCapability = "unsupported" := by kernel_rfl

private def src_badHelper := "Promise.resolve(9007199254740991).then(function(){return Promise.resolve();}).then($DONE,$DONE);var then=Promise.prototype.then;Promise.prototype.then=function(resolve,reject){assert.sameValue(Boolean(resolve),false);assert.throws(TypeError,()=>{new resolve();});assert.sameValue(resolve.length,1);assert.sameValue(resolve.name,'');return then.call(this,resolve,reject);};"
theorem badHelper : verdict true src_badHelper = "unsupported" := by kernel_rfl

private def src_nonInteger := "Promise.resolve(0.1).then(function(){return Promise.resolve();}).then($DONE,$DONE);var then=Promise.prototype.then;Promise.prototype.then=function(resolve,reject){assert.sameValue(isConstructor(resolve),false);assert.throws(TypeError,()=>{new resolve();});assert.sameValue(resolve.length,1);assert.sameValue(resolve.name,'');return then.call(this,resolve,reject);};"
theorem nonInteger : verdict true src_nonInteger = "unsupported" := by kernel_rfl

private def src_overflow := "Promise.resolve(9007199254740992).then(function(){return Promise.resolve();}).then($DONE,$DONE);var then=Promise.prototype.then;Promise.prototype.then=function(resolve,reject){assert.sameValue(isConstructor(resolve),false);assert.throws(TypeError,()=>{new resolve();});assert.sameValue(resolve.length,1);assert.sameValue(resolve.name,'');return then.call(this,resolve,reject);};"
theorem overflow : verdict true src_overflow = "unsupported" := by kernel_rfl

private def src_helperRequired := "Promise.resolve(9007199254740991).then(function(){return Promise.resolve();}).then($DONE,$DONE);var then=Promise.prototype.then;Promise.prototype.then=function(resolve,reject){assert.sameValue(isConstructor(resolve),false);assert.throws(TypeError,()=>{new resolve();});assert.sameValue(resolve.length,1);assert.sameValue(resolve.name,'');return then.call(this,resolve,reject);};"
theorem helperRequired : verdict false src_helperRequired = "unsupported" := by kernel_rfl

private def src_helperUnexpected := "var count=0;class FooPromise extends Promise{constructor(resolve,reject){count++;return super(resolve,reject);}}FooPromise.resolve().finally(()=>{}).then(()=>{assert.sameValue(count,7);}).then($DONE,$DONE);"
theorem helperUnexpected : verdict true src_helperUnexpected = "unsupported" := by kernel_rfl

private def src_thunkValue := "var value={};Promise.resolve(value).finally(function(){}).then(()=>$DONE(),$DONE);var calls=0;var expected=[{length:0,name:''},{length:1,name:''}];var then=Promise.prototype.then;Promise.prototype.then=function(resolve){assert.sameValue(isConstructor(resolve),false);assert.throws(TypeError,()=>{new resolve();});assert.sameValue(resolve.length,expected[calls].length);assert.sameValue(resolve.name,expected[calls].name);if(calls===0){assert.sameValue(resolve(),value);}calls+=1;return then.call(this,resolve);};"
theorem thunkValue : verdict true src_thunkValue = "passed" := by kernel_rfl

private def src_wrongLength := "var value={};Promise.resolve(value).finally(function(){}).then(()=>$DONE(),$DONE);var calls=0;var expected=[{length:1,name:''},{length:1,name:''}];var then=Promise.prototype.then;Promise.prototype.then=function(resolve){assert.sameValue(isConstructor(resolve),false);assert.throws(TypeError,()=>{new resolve();});assert.sameValue(resolve.length,expected[calls].length);assert.sameValue(resolve.name,expected[calls].name);if(calls===0){assert.sameValue(resolve(),value);}calls+=1;return then.call(this,resolve);};"
theorem wrongLength : verdict true src_wrongLength = "failed" := by kernel_rfl

private def src_wrongName := "var value={};Promise.resolve(value).finally(function(){}).then(()=>$DONE(),$DONE);var calls=0;var expected=[{length:0,name:''},{length:1,name:'x'}];var then=Promise.prototype.then;Promise.prototype.then=function(resolve){assert.sameValue(isConstructor(resolve),false);assert.throws(TypeError,()=>{new resolve();});assert.sameValue(resolve.length,expected[calls].length);assert.sameValue(resolve.name,expected[calls].name);if(calls===0){assert.sameValue(resolve(),value);}calls+=1;return then.call(this,resolve);};"
theorem wrongName : verdict true src_wrongName = "failed" := by kernel_rfl

private def src_mutatedTable := "var value={};Promise.resolve(value).finally(function(){}).then(()=>$DONE(),$DONE);var calls=0;var expected=[{length:0,name:''},{length:1,name:''}];var then=Promise.prototype.then;Promise.prototype.then=function(resolve){assert.sameValue(isConstructor(resolve),false);assert.throws(TypeError,()=>{new resolve();});assert.sameValue(resolve.length,expected[calls].length);assert.sameValue(resolve.name,expected[calls].name);if(calls===0){assert.sameValue(resolve(),value);}calls+=0;return then.call(this,resolve);};"
theorem mutatedTable : verdict true src_mutatedTable = "unsupported" := by kernel_rfl

private def src_extraStatement := "var value={};Promise.resolve(value).finally(function(){}).then(()=>$DONE(),$DONE);var calls=0;var expected=[{length:0,name:''},{length:1,name:''}];var then=Promise.prototype.then;Promise.prototype.then=function(resolve){assert.sameValue(isConstructor(resolve),false);assert.throws(TypeError,()=>{new resolve();});assert.sameValue(resolve.length,expected[calls].length);assert.sameValue(resolve.name,expected[calls].name);if(calls===0){assert.sameValue(resolve(),value);}$DONE();calls+=1;return then.call(this,resolve);};"
theorem extraStatement : verdict true src_extraStatement = "unsupported" := by kernel_rfl

private def src_forwardMore := "var value={};Promise.resolve(value).finally(function(){}).then(()=>$DONE(),$DONE);var calls=0;var expected=[{length:0,name:''},{length:1,name:''}];var then=Promise.prototype.then;Promise.prototype.then=function(resolve){assert.sameValue(isConstructor(resolve),false);assert.throws(TypeError,()=>{new resolve();});assert.sameValue(resolve.length,expected[calls].length);assert.sameValue(resolve.name,expected[calls].name);if(calls===0){assert.sameValue(resolve(),value);}calls+=1;return then.call(this,resolve,undefined);};"
theorem forwardMore : verdict true src_forwardMore = "unsupported" := by kernel_rfl

private def src_thunkThrow := "class MyError extends Error{}var myError=new MyError();Promise.reject(myError).finally(function(){}).then(function(value){$DONE(\"unexpected\"+value);},function(reason){if(reason===myError){$DONE();}else{$DONE(reason);}});var calls=0;var expected=[{length:0,name:''},{length:1,name:''}];var then=Promise.prototype.then;Promise.prototype.then=function(resolve,reject){assert.sameValue(resolve.length,expected[calls].length);assert.sameValue(resolve.name,expected[calls].name);if(calls===0){assert.throws(MyError,resolve);assert.sameValue(arguments.length,1);}else{assert.sameValue(isConstructor(reject),false);assert.throws(TypeError,()=>{new reject();});assert.sameValue(arguments.length,2);}calls+=1;return then.call(this,resolve,reject);};"
theorem thunkThrow : verdict true src_thunkThrow = "passed" := by kernel_rfl

private def src_wrongArity := "class MyError extends Error{}var myError=new MyError();Promise.reject(myError).finally(function(){}).then(function(value){$DONE(\"unexpected\"+value);},function(reason){if(reason===myError){$DONE();}else{$DONE(reason);}});var calls=0;var expected=[{length:0,name:''},{length:1,name:''}];var then=Promise.prototype.then;Promise.prototype.then=function(resolve,reject){assert.sameValue(resolve.length,expected[calls].length);assert.sameValue(resolve.name,expected[calls].name);if(calls===0){assert.throws(MyError,resolve);assert.sameValue(arguments.length,2);}else{assert.sameValue(isConstructor(reject),false);assert.throws(TypeError,()=>{new reject();});assert.sameValue(arguments.length,2);}calls+=1;return then.call(this,resolve,reject);};"
theorem wrongArity : verdict true src_wrongArity = "failed" := by kernel_rfl

private def src_secondArity := "class MyError extends Error{}var myError=new MyError();Promise.reject(myError).finally(function(){}).then(function(value){$DONE(\"unexpected\"+value);},function(reason){if(reason===myError){$DONE();}else{$DONE(reason);}});var calls=0;var expected=[{length:0,name:''},{length:1,name:''}];var then=Promise.prototype.then;Promise.prototype.then=function(resolve,reject){assert.sameValue(resolve.length,expected[calls].length);assert.sameValue(resolve.name,expected[calls].name);if(calls===0){assert.throws(MyError,resolve);assert.sameValue(arguments.length,1);}else{assert.sameValue(isConstructor(reject),false);assert.throws(TypeError,()=>{new reject();});assert.sameValue(arguments.length,1);}calls+=1;return then.call(this,resolve,reject);};"
theorem secondArity : verdict true src_secondArity = "unhandledReported" := by kernel_rfl

private def src_differentThrow := "class MyError extends Error{}var myError=new MyError();Promise.reject(myError).finally(function(){}).then(function(value){$DONE(\"unexpected\"+value);},function(reason){if(reason===myError){$DONE();}else{$DONE(reason);}});var calls=0;var expected=[{length:0,name:''},{length:1,name:''}];var then=Promise.prototype.then;Promise.prototype.then=function(resolve,reject){assert.sameValue(resolve.length,expected[calls].length);assert.sameValue(resolve.name,expected[calls].name);if(calls===0){assert.throws(TypeError,resolve);assert.sameValue(arguments.length,1);}else{assert.sameValue(isConstructor(reject),false);assert.throws(TypeError,()=>{new reject();});assert.sameValue(arguments.length,2);}calls+=1;return then.call(this,resolve,reject);};"
theorem differentThrow : verdict true src_differentThrow = "unsupported" := by kernel_rfl

private def src_swappedHandlers := "class MyError extends Error{}var myError=new MyError();Promise.reject(myError).finally(function(){}).then(function(value){$DONE(\"unexpected\"+value);},function(reason){if(reason===myError){$DONE();}else{$DONE(reason);}});var calls=0;var expected=[{length:0,name:''},{length:1,name:''}];var then=Promise.prototype.then;Promise.prototype.then=function(resolve,reject){assert.sameValue(resolve.length,expected[calls].length);assert.sameValue(resolve.name,expected[calls].name);if(calls===0){assert.throws(MyError,resolve);assert.sameValue(arguments.length,1);}else{assert.sameValue(isConstructor(reject),false);assert.throws(TypeError,()=>{new reject();});assert.sameValue(arguments.length,2);}calls+=1;return then.call(this,reject,resolve);};"
theorem swappedHandlers : verdict true src_swappedHandlers = "unsupported" := by kernel_rfl

private def src_wrongGuard := "class MyError extends Error{}var myError=new MyError();Promise.reject(myError).finally(function(){}).then(function(value){$DONE(\"unexpected\"+value);},function(reason){if(reason===value){$DONE();}else{$DONE(reason);}});var calls=0;var expected=[{length:0,name:''},{length:1,name:''}];var then=Promise.prototype.then;Promise.prototype.then=function(resolve,reject){assert.sameValue(resolve.length,expected[calls].length);assert.sameValue(resolve.name,expected[calls].name);if(calls===0){assert.throws(MyError,resolve);assert.sameValue(arguments.length,1);}else{assert.sameValue(isConstructor(reject),false);assert.throws(TypeError,()=>{new reject();});assert.sameValue(arguments.length,2);}calls+=1;return then.call(this,resolve,reject);};"
theorem wrongGuard : verdict true src_wrongGuard = "unsupported" := by kernel_rfl

end JsProof.Test262.AsyncPromiseFinally.Tests

#print axioms JsProof.Test262.AsyncPromiseFinally.Seed
#print axioms JsProof.Test262.AsyncPromiseFinally.Expected
#print axioms JsProof.Test262.AsyncPromiseFinally.File
#print axioms JsProof.Test262.AsyncPromiseFinally.File.helper
#print axioms JsProof.Test262.AsyncPromiseFinally.File.isResolving
#print axioms JsProof.Test262.AsyncPromiseFinally.File.hasHost
#print axioms JsProof.Test262.AsyncPromiseFinally.File.hasBoth
#print axioms JsProof.Test262.AsyncPromiseFinally.original
#print axioms JsProof.Test262.AsyncPromiseFinally.File.initial
#print axioms JsProof.Test262.AsyncPromiseFinally.File.expected
#print axioms JsProof.Test262.AsyncPromiseFinally.Constructor
#print axioms JsProof.Test262.AsyncPromiseFinally.File.family
#print axioms JsProof.Test262.AsyncPromiseFinally.Generated
#print axioms JsProof.Test262.AsyncPromiseFinally.Handler
#print axioms JsProof.Test262.AsyncPromiseFinally.Route
#print axioms JsProof.Test262.AsyncPromiseFinally.Call
#print axioms JsProof.Test262.AsyncPromiseFinally.Cause
#print axioms JsProof.Test262.AsyncPromiseFinally.Birth
#print axioms JsProof.Test262.AsyncPromiseFinally.State
#print axioms JsProof.Test262.AsyncPromiseFinally.State.replace
#print axioms JsProof.Test262.AsyncPromiseFinally.State.publicCalls
#print axioms JsProof.Test262.AsyncPromiseFinally.State.on
#print axioms JsProof.Test262.AsyncPromiseFinally.Route.target
#print axioms JsProof.Test262.AsyncPromiseFinally.Route.cause
#print axioms JsProof.Test262.AsyncPromiseFinally.Route.internal
#print axioms JsProof.Test262.AsyncPromiseFinally.Generated.arity
#print axioms JsProof.Test262.AsyncPromiseFinally.Generated.name
#print axioms JsProof.Test262.AsyncPromiseFinally.FunctionKind
#print axioms JsProof.Test262.AsyncPromiseFinally.FunctionKind.constructible
#print axioms JsProof.Test262.AsyncPromiseFinally.Construction
#print axioms JsProof.Test262.AsyncPromiseFinally.construct
#print axioms JsProof.Test262.AsyncPromiseFinally.helper
#print axioms JsProof.Test262.AsyncPromiseFinally.cannot_construct
#print axioms JsProof.Test262.AsyncPromiseFinally.Generated.invoke
#print axioms JsProof.Test262.AsyncPromiseFinally.Route.arguments
#print axioms JsProof.Test262.AsyncPromiseFinally.argument
#print axioms JsProof.Test262.AsyncPromiseFinally.Call.get
#print axioms JsProof.Test262.AsyncPromiseFinally.File.exposes
#print axioms JsProof.Test262.AsyncPromiseFinally.File.forwarded
#print axioms JsProof.Test262.AsyncPromiseFinally.makeCall
#print axioms JsProof.Test262.AsyncPromiseFinally.thunk_argument
#print axioms JsProof.Test262.AsyncPromiseFinally.pair_arguments
#print axioms JsProof.Test262.AsyncPromiseFinally.one_passed
#print axioms JsProof.Test262.AsyncPromiseFinally.undefined_second
#print axioms JsProof.Test262.AsyncPromiseFinally.select
#print axioms JsProof.Test262.AsyncPromiseFinally.Generated.descriptors
#print axioms JsProof.Test262.AsyncPromiseFinally.Generated.newChecks
#print axioms JsProof.Test262.AsyncPromiseFinally.checks
#print axioms JsProof.Test262.AsyncPromiseFinally.verify
#print axioms JsProof.Test262.AsyncPromiseFinally.verify_segment
#print axioms JsProof.Test262.AsyncPromiseFinally.verify_iff
#print axioms JsProof.Test262.AsyncPromiseFinally.verify_error
#print axioms JsProof.Test262.AsyncPromiseFinally.constructPromise
#print axioms JsProof.Test262.AsyncPromiseFinally.immediate
#print axioms JsProof.Test262.AsyncPromiseFinally.State.constructorOf
#print axioms JsProof.Test262.AsyncPromiseFinally.promiseResolve
#print axioms JsProof.Test262.AsyncPromiseFinally.reuse_same
#print axioms JsProof.Test262.AsyncPromiseFinally.counted
#print axioms JsProof.Test262.AsyncPromiseFinally.Application
#print axioms JsProof.Test262.AsyncPromiseFinally.delegate
#print axioms JsProof.Test262.AsyncPromiseFinally.afterCheck
#print axioms JsProof.Test262.AsyncPromiseFinally.register
#print axioms JsProof.Test262.AsyncPromiseFinally.denied_before_constructor
#print axioms JsProof.Test262.AsyncPromiseFinally.immediate_segment
#print axioms JsProof.Test262.AsyncPromiseFinally.resolve_segment
#print axioms JsProof.Test262.AsyncPromiseFinally.delegate_segment
#print axioms JsProof.Test262.AsyncPromiseFinally.afterCheck_segment
#print axioms JsProof.Test262.AsyncPromiseFinally.register_segment
#print axioms JsProof.Test262.AsyncPromiseFinally.initialWorld
#print axioms JsProof.Test262.AsyncPromiseFinally.File.origin
#print axioms JsProof.Test262.AsyncPromiseFinally.File.prepare
#print axioms JsProof.Test262.AsyncPromiseFinally.File.routes
#print axioms JsProof.Test262.AsyncPromiseFinally.registerAll
#print axioms JsProof.Test262.AsyncPromiseFinally.File.launch
#print axioms JsProof.Test262.AsyncPromiseFinally.prepare_segment
#print axioms JsProof.Test262.AsyncPromiseFinally.registerAll_segment
#print axioms JsProof.Test262.AsyncPromiseFinally.launch_segment
#print axioms JsProof.Test262.AsyncPromiseFinally.State.attempt
#print axioms JsProof.Test262.AsyncPromiseFinally.State.handler
#print axioms JsProof.Test262.AsyncPromiseFinally.State.report
#print axioms JsProof.Test262.AsyncPromiseFinally.State.assertions
#print axioms JsProof.Test262.AsyncPromiseFinally.observeCalls
#print axioms JsProof.Test262.AsyncPromiseFinally.observed
#print axioms JsProof.Test262.AsyncPromiseFinally.observer
#print axioms JsProof.Test262.AsyncPromiseFinally.attempt_segment
#print axioms JsProof.Test262.AsyncPromiseFinally.handler_segment
#print axioms JsProof.Test262.AsyncPromiseFinally.report_segment
#print axioms JsProof.Test262.AsyncPromiseFinally.assertions_segment
#print axioms JsProof.Test262.AsyncPromiseFinally.observed_segment
#print axioms JsProof.Test262.AsyncPromiseFinally.observer_segment
#print axioms JsProof.Test262.AsyncPromiseFinally.File.cleanupResult
#print axioms JsProof.Test262.AsyncPromiseFinally.adopted
#print axioms JsProof.Test262.AsyncPromiseFinally.cleanup
#print axioms JsProof.Test262.AsyncPromiseFinally.returned
#print axioms JsProof.Test262.AsyncPromiseFinally.dispatched
#print axioms JsProof.Test262.AsyncPromiseFinally.assimilate
#print axioms JsProof.Test262.AsyncPromiseFinally.State.native
#print axioms JsProof.Test262.AsyncPromiseFinally.forward
#print axioms JsProof.Test262.AsyncPromiseFinally.Task
#print axioms JsProof.Test262.AsyncPromiseFinally.decode
#print axioms JsProof.Test262.AsyncPromiseFinally.dispatch
#print axioms JsProof.Test262.AsyncPromiseFinally.handle
#print axioms JsProof.Test262.AsyncPromiseFinally.pop
#print axioms JsProof.Test262.AsyncPromiseFinally.File.engine
#print axioms JsProof.Test262.AsyncPromiseFinally.dropped_rejection
#print axioms JsProof.Test262.AsyncPromiseFinally.dispatch_error
#print axioms JsProof.Test262.AsyncPromiseFinally.adopted_segment
#print axioms JsProof.Test262.AsyncPromiseFinally.cleanup_segment
#print axioms JsProof.Test262.AsyncPromiseFinally.returned_segment
#print axioms JsProof.Test262.AsyncPromiseFinally.dispatched_segment
#print axioms JsProof.Test262.AsyncPromiseFinally.assimilate_segment
#print axioms JsProof.Test262.AsyncPromiseFinally.native_segment
#print axioms JsProof.Test262.AsyncPromiseFinally.forward_segment
#print axioms JsProof.Test262.AsyncPromiseFinally.dispatch_segment
#print axioms JsProof.Test262.AsyncPromiseFinally.handle_segment
#print axioms JsProof.Test262.AsyncPromiseFinally.File.run
#print axioms JsProof.Test262.AsyncPromiseFinally.File.Execution
#print axioms JsProof.Test262.AsyncPromiseFinally.File.run_iff
#print axioms JsProof.Test262.AsyncPromiseFinally.File.Execution.unique
#print axioms JsProof.Test262.AsyncPromiseFinally.advance
#print axioms JsProof.Test262.AsyncPromiseFinally.advance_suffix
#print axioms JsProof.Test262.AsyncPromiseFinally.File.pause
#print axioms JsProof.Test262.AsyncPromiseFinally.File.Execution.boundary
#print axioms JsProof.Test262.AsyncPromiseFinally.job_effects
#print axioms JsProof.Test262.AsyncPromiseFinally.job_promises
#print axioms JsProof.Test262.AsyncPromiseFinally.settled
#print axioms JsProof.Test262.AsyncPromiseFinally.fifo
#print axioms JsProof.Test262.AsyncPromiseFinally.File.Execution.effects
#print axioms JsProof.Test262.AsyncPromiseFinally.File.Execution.atMostOnce
#print axioms JsProof.Test262.AsyncPromiseFinally.File.Execution.host_events
#print axioms JsProof.Test262.AsyncPromiseFinally.watcher
#print axioms JsProof.Test262.AsyncPromiseFinally.birthTrace
#print axioms JsProof.Test262.AsyncPromiseFinally.Counted
#print axioms JsProof.Test262.AsyncPromiseFinally.seven
#print axioms JsProof.Test262.AsyncPromiseFinally.count_observation
#print axioms JsProof.Test262.AsyncPromiseFinally.Reused
#print axioms JsProof.Test262.AsyncPromiseFinally.five
#print axioms JsProof.Test262.AsyncPromiseFinally.Reused.closure
#print axioms JsProof.Test262.AsyncPromiseFinally.saved_thrower
#print axioms JsProof.Test262.AsyncPromiseFinally.saved_value
#print axioms JsProof.Test262.AsyncPromiseFinally.reuse_observation
#print axioms JsProof.Test262.AsyncPromiseFinally.resultAt
#print axioms JsProof.Test262.AsyncPromiseFinally.resultAt_iff
#print axioms JsProof.Test262.AsyncPromiseFinally.File.destination
#print axioms JsProof.Test262.AsyncPromiseFinally.File.observations
#print axioms JsProof.Test262.AsyncPromiseFinally.File.receivers
#print axioms JsProof.Test262.AsyncPromiseFinally.settledAll
#print axioms JsProof.Test262.AsyncPromiseFinally.settledAll_ok
#print axioms JsProof.Test262.AsyncPromiseFinally.File.complete
#print axioms JsProof.Test262.AsyncPromiseFinally.File.Success
#print axioms JsProof.Test262.AsyncPromiseFinally.File.check
#print axioms JsProof.Test262.AsyncPromiseFinally.File.check_iff
#print axioms JsProof.Test262.AsyncPromiseFinally.File.Post
#print axioms JsProof.Test262.AsyncPromiseFinally.File.Success.post
#print axioms JsProof.Test262.AsyncPromiseFinally.Tokens
#print axioms JsProof.Test262.AsyncPromiseFinally.Reader
#print axioms JsProof.Test262.AsyncPromiseFinally.lexAll
#print axioms JsProof.Test262.AsyncPromiseFinally.narrow
#print axioms JsProof.Test262.AsyncPromiseFinally.arrow
#print axioms JsProof.Test262.AsyncPromiseFinally.same
#print axioms JsProof.Test262.AsyncPromiseFinally.sameNumber
#print axioms JsProof.Test262.AsyncPromiseFinally.sameName
#print axioms JsProof.Test262.AsyncPromiseFinally.host
#print axioms JsProof.Test262.AsyncPromiseFinally.firstArm
#print axioms JsProof.Test262.AsyncPromiseFinally.observerArrow
#print axioms JsProof.Test262.AsyncPromiseFinally.thenOverride
#print axioms JsProof.Test262.AsyncPromiseFinally.thenReturn
#print axioms JsProof.Test262.AsyncPromiseFinally.constructorChecks
#print axioms JsProof.Test262.AsyncPromiseFinally.readSeed
#print axioms JsProof.Test262.AsyncPromiseFinally.readCount
#print axioms JsProof.Test262.AsyncPromiseFinally.readResolving
#print axioms JsProof.Test262.AsyncPromiseFinally.readExpected
#print axioms JsProof.Test262.AsyncPromiseFinally.readGuarded
#print axioms JsProof.Test262.AsyncPromiseFinally.readValue
#print axioms JsProof.Test262.AsyncPromiseFinally.tableLookup
#print axioms JsProof.Test262.AsyncPromiseFinally.arityBranches
#print axioms JsProof.Test262.AsyncPromiseFinally.readThunk
#print axioms JsProof.Test262.AsyncPromiseFinally.readStored
#print axioms JsProof.Test262.AsyncPromiseFinally.readLogged
#print axioms JsProof.Test262.AsyncPromiseFinally.readReuse
#print axioms JsProof.Test262.AsyncPromiseFinally.readFile
#print axioms JsProof.Test262.AsyncPromiseFinally.parse
#print axioms JsProof.Test262.AsyncPromiseFinally.parse_iff
#print axioms JsProof.Test262.AsyncPromiseFinally.Pass
#print axioms JsProof.Test262.AsyncPromiseFinally.pass
#print axioms JsProof.Test262.AsyncPromiseFinally.Pass.checked
#print axioms JsProof.Test262.AsyncPromiseFinally.Pass.completed
#print axioms JsProof.Test262.AsyncPromiseFinally.Tests.constructorCount
#print axioms JsProof.Test262.AsyncPromiseFinally.Tests.offByOne
#print axioms JsProof.Test262.AsyncPromiseFinally.Tests.beforePostfix
#print axioms JsProof.Test262.AsyncPromiseFinally.Tests.afterReturn
#print axioms JsProof.Test262.AsyncPromiseFinally.Tests.beforeArrow
#print axioms JsProof.Test262.AsyncPromiseFinally.Tests.overridingSpecies
#print axioms JsProof.Test262.AsyncPromiseFinally.Tests.injectedArgument
#print axioms JsProof.Test262.AsyncPromiseFinally.Tests.reuseZero
#print axioms JsProof.Test262.AsyncPromiseFinally.Tests.missedRegistration
#print axioms JsProof.Test262.AsyncPromiseFinally.Tests.notUnique
#print axioms JsProof.Test262.AsyncPromiseFinally.Tests.badIndex
#print axioms JsProof.Test262.AsyncPromiseFinally.Tests.differentIndex
#print axioms JsProof.Test262.AsyncPromiseFinally.Tests.wrongIdentity
#print axioms JsProof.Test262.AsyncPromiseFinally.Tests.wrongReceiver
#print axioms JsProof.Test262.AsyncPromiseFinally.Tests.noReturn
#print axioms JsProof.Test262.AsyncPromiseFinally.Tests.invertedFilter
#print axioms JsProof.Test262.AsyncPromiseFinally.Tests.safeInteger
#print axioms JsProof.Test262.AsyncPromiseFinally.Tests.badResolverLength
#print axioms JsProof.Test262.AsyncPromiseFinally.Tests.badResolverName
#print axioms JsProof.Test262.AsyncPromiseFinally.Tests.confusedCapability
#print axioms JsProof.Test262.AsyncPromiseFinally.Tests.badHelper
#print axioms JsProof.Test262.AsyncPromiseFinally.Tests.nonInteger
#print axioms JsProof.Test262.AsyncPromiseFinally.Tests.overflow
#print axioms JsProof.Test262.AsyncPromiseFinally.Tests.helperRequired
#print axioms JsProof.Test262.AsyncPromiseFinally.Tests.helperUnexpected
#print axioms JsProof.Test262.AsyncPromiseFinally.Tests.thunkValue
#print axioms JsProof.Test262.AsyncPromiseFinally.Tests.wrongLength
#print axioms JsProof.Test262.AsyncPromiseFinally.Tests.wrongName
#print axioms JsProof.Test262.AsyncPromiseFinally.Tests.mutatedTable
#print axioms JsProof.Test262.AsyncPromiseFinally.Tests.extraStatement
#print axioms JsProof.Test262.AsyncPromiseFinally.Tests.forwardMore
#print axioms JsProof.Test262.AsyncPromiseFinally.Tests.thunkThrow
#print axioms JsProof.Test262.AsyncPromiseFinally.Tests.wrongArity
#print axioms JsProof.Test262.AsyncPromiseFinally.Tests.secondArity
#print axioms JsProof.Test262.AsyncPromiseFinally.Tests.differentThrow
#print axioms JsProof.Test262.AsyncPromiseFinally.Tests.swappedHandlers
#print axioms JsProof.Test262.AsyncPromiseFinally.Tests.wrongGuard
