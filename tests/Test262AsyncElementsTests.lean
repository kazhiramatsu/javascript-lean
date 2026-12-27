import Test262Reflexivity
import Test262AsyncElements
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.AsyncElements.Tests


private def verdict (s : String) : String := Id.run do
  let .ok ts := lexAll s | return "unsupported"
  let some p := read ts | return "unsupported"
  return if p.check then "passed" else "failed"

private def src_privateAccess := "class C { async m(){return 42;} #x; set #v(value){this.#x=value;} get #v(){return this.#x;} setX(value){this.#v=value;return this.#v;} } var c=new C(); assert(!Object.prototype.hasOwnProperty.call(c,'m')); assert.sameValue(c.m,C.prototype.m); verifyProperty(C.prototype,'m',{enumerable:false,configurable:true,writable:true,},{restore:true}); c.m().then(function(v){assert.sameValue(v,42);function assertions(){function $DONE(error){if(error){throw new Test262Error('Test262:AsyncTestFailure')}}assert.sameValue(c.setX(7),7);} return Promise.resolve(assertions());}).then($DONE,$DONE);"
theorem privateAccess : verdict src_privateAccess = "passed" := by kernel_rfl

private def src_staticReturnAwait := "class C { static async *m(){return 42;} #x; set #v(value){this.#x=value;} get #v(){return this.#x;} setX(value){this.#v=value;return this.#v;} } var c=new C(); assert(!Object.prototype.hasOwnProperty.call(c,'m')); assert(!Object.prototype.hasOwnProperty.call(C.prototype,'m')); verifyProperty(C,'m',{enumerable:false,configurable:true,writable:true,},{restore:true}); C.m().next().then(function(v){assert.sameValue(v.value,42);assert.sameValue(v.done,true);function assertions(){function $DONE(error){if(error){throw new Test262Error('Test262:AsyncTestFailure')}}assert.sameValue(c.setX(7),7);} return Promise.resolve(assertions());}).then($DONE,$DONE);"
theorem staticReturnAwait : verdict src_staticReturnAwait = "passed" := by kernel_rfl

private def src_symbolic := "var x=Symbol(); var C=class { async *m(){return 42;} [x]=17; }; var c=new C(); assert(!Object.prototype.hasOwnProperty.call(c,'m')); assert.sameValue(c.m,C.prototype.m); verifyProperty(C.prototype,'m',{enumerable:false,configurable:true,writable:true,},{restore:true}); c.m().next().then(function(v){assert.sameValue(v.value,42);assert.sameValue(v.done,true);function assertions(){function $DONE(error){if(error){throw new Test262Error('Test262:AsyncTestFailure')}}verifyProperty(c,x,{enumerable:true,configurable:true,writable:true,value:17});} return Promise.resolve(assertions());}).then($DONE,$DONE);"
theorem symbolic : verdict src_symbolic = "passed" := by kernel_rfl

private def src_delegated := "class C { static async m(){return 42;} static *#f(value){yield * value;} static get f(){return this.#f;} } var c=new C(); assert(!Object.prototype.hasOwnProperty.call(c,'m')); assert(!Object.prototype.hasOwnProperty.call(C.prototype,'m')); verifyProperty(C,'m',{enumerable:false,configurable:true,writable:true,},{restore:true}); C.m().then(function(v){assert.sameValue(v,42);function assertions(){function $DONE(error){if(error){throw new Test262Error('Test262:AsyncTestFailure')}}assert.sameValue(C.f([4]).next().value,4);} return Promise.resolve(assertions());}).then($DONE,$DONE);"
theorem delegated : verdict src_delegated = "passed" := by kernel_rfl

private def src_wrongValue := "class C { async m(){return 42;} #x; set #v(value){this.#x=value;} get #v(){return this.#x;} setX(value){this.#v=value;return this.#v;} } var c=new C(); assert(!Object.prototype.hasOwnProperty.call(c,'m')); assert.sameValue(c.m,C.prototype.m); verifyProperty(C.prototype,'m',{enumerable:false,configurable:true,writable:true,},{restore:true}); c.m().then(function(v){assert.sameValue(v,41);function assertions(){function $DONE(error){if(error){throw new Test262Error('Test262:AsyncTestFailure')}}assert.sameValue(c.setX(7),7);} return Promise.resolve(assertions());}).then($DONE,$DONE);"
theorem wrongValue : verdict src_wrongValue = "failed" := by kernel_rfl

private def src_wrongGenValue := "class C { static async *m(){return 17;} #x; set #v(value){this.#x=value;} get #v(){return this.#x;} setX(value){this.#v=value;return this.#v;} } var c=new C(); assert(!Object.prototype.hasOwnProperty.call(c,'m')); assert(!Object.prototype.hasOwnProperty.call(C.prototype,'m')); verifyProperty(C,'m',{enumerable:false,configurable:true,writable:true,},{restore:true}); C.m().next().then(function(v){assert.sameValue(v.value,42);assert.sameValue(v.done,true);function assertions(){function $DONE(error){if(error){throw new Test262Error('Test262:AsyncTestFailure')}}assert.sameValue(c.setX(7),7);} return Promise.resolve(assertions());}).then($DONE,$DONE);"
theorem wrongGenValue : verdict src_wrongGenValue = "failed" := by kernel_rfl

private def src_wrongPrivate := "class C { async m(){return 42;} #x; set #v(value){this.#x=value;} get #v(){return this.#x;} setX(value){this.#v=value;return this.#v;} } var c=new C(); assert(!Object.prototype.hasOwnProperty.call(c,'m')); assert.sameValue(c.m,C.prototype.m); verifyProperty(C.prototype,'m',{enumerable:false,configurable:true,writable:true,},{restore:true}); c.m().then(function(v){assert.sameValue(v,42);function assertions(){function $DONE(error){if(error){throw new Test262Error('Test262:AsyncTestFailure')}}assert.sameValue(c.setX(7),9);} return Promise.resolve(assertions());}).then($DONE,$DONE);"
theorem wrongPrivate : verdict src_wrongPrivate = "failed" := by kernel_rfl

private def src_wrongBrand := "class C { async m(){return 42;} #x; static set #v(value){this.#x=value;} static get #v(){return this.#x;} setX(value){this.#v=value;return this.#v;} } var c=new C(); assert(!Object.prototype.hasOwnProperty.call(c,'m')); assert.sameValue(c.m,C.prototype.m); verifyProperty(C.prototype,'m',{enumerable:false,configurable:true,writable:true,},{restore:true}); c.m().then(function(v){assert.sameValue(v,42);function assertions(){function $DONE(error){if(error){throw new Test262Error('Test262:AsyncTestFailure')}}assert.sameValue(c.setX(7),7);} return Promise.resolve(assertions());}).then($DONE,$DONE);"
theorem wrongBrand : verdict src_wrongBrand = "failed" := by kernel_rfl

private def src_callbackThrows := "class C { static async *m(){return 42;} #x; set #v(value){this.#x=value;} get #v(){return this.#x;} setX(value){throw new Test262Error('bad');} } var c=new C(); assert(!Object.prototype.hasOwnProperty.call(c,'m')); assert(!Object.prototype.hasOwnProperty.call(C.prototype,'m')); verifyProperty(C,'m',{enumerable:false,configurable:true,writable:true,},{restore:true}); C.m().next().then(function(v){assert.sameValue(v.value,42);assert.sameValue(v.done,true);function assertions(){function $DONE(error){if(error){throw new Test262Error('Test262:AsyncTestFailure')}}assert.sameValue(c.setX(7),7);} return Promise.resolve(assertions());}).then($DONE,$DONE);"
theorem callbackThrows : verdict src_callbackThrows = "failed" := by kernel_rfl

private def src_wrongField := "var x=Symbol(); var C=class { async *m(){return 42;} [x]=17; }; var c=new C(); assert(!Object.prototype.hasOwnProperty.call(c,'m')); assert.sameValue(c.m,C.prototype.m); verifyProperty(C.prototype,'m',{enumerable:false,configurable:true,writable:true,},{restore:true}); c.m().next().then(function(v){assert.sameValue(v.value,42);assert.sameValue(v.done,true);function assertions(){function $DONE(error){if(error){throw new Test262Error('Test262:AsyncTestFailure')}}verifyProperty(c,x,{enumerable:true,configurable:true,writable:true,value:14});} return Promise.resolve(assertions());}).then($DONE,$DONE);"
theorem wrongField : verdict src_wrongField = "failed" := by kernel_rfl

private def src_afterDelete := "var x=Symbol(); var C=class { async *m(){return 42;} [x]=17; }; var c=new C(); assert(!Object.prototype.hasOwnProperty.call(c,'m')); assert.sameValue(c.m,C.prototype.m); verifyProperty(C.prototype,'m',{enumerable:false,configurable:true,writable:true,},{restore:true}); c.m().next().then(function(v){assert.sameValue(v.value,42);assert.sameValue(v.done,true);function assertions(){function $DONE(error){if(error){throw new Test262Error('Test262:AsyncTestFailure')}}verifyProperty(c,x,{enumerable:true,configurable:true,writable:true,value:17});assert(Object.prototype.hasOwnProperty.call(c,x));} return Promise.resolve(assertions());}).then($DONE,$DONE);"
theorem afterDelete : verdict src_afterDelete = "failed" := by kernel_rfl

private def src_wrongDelegated := "class C { static async m(){return 42;} static *#f(value){yield * value;} static get f(){return this.#f;} } var c=new C(); assert(!Object.prototype.hasOwnProperty.call(c,'m')); assert(!Object.prototype.hasOwnProperty.call(C.prototype,'m')); verifyProperty(C,'m',{enumerable:false,configurable:true,writable:true,},{restore:true}); C.m().then(function(v){assert.sameValue(v,42);function assertions(){function $DONE(error){if(error){throw new Test262Error('Test262:AsyncTestFailure')}}assert.sameValue(C.f([4]).next().value,9);} return Promise.resolve(assertions());}).then($DONE,$DONE);"
theorem wrongDelegated : verdict src_wrongDelegated = "failed" := by kernel_rfl

private def src_headLine := "class C { async\nm(){return 42;} #x; set #v(value){this.#x=value;} get #v(){return this.#x;} setX(value){this.#v=value;return this.#v;} } var c=new C(); assert(!Object.prototype.hasOwnProperty.call(c,'m')); assert.sameValue(c.m,C.prototype.m); verifyProperty(C.prototype,'m',{enumerable:false,configurable:true,writable:true,},{restore:true}); c.m().then(function(v){assert.sameValue(v,42);function assertions(){function $DONE(error){if(error){throw new Test262Error('Test262:AsyncTestFailure')}}assert.sameValue(c.setX(7),7);} return Promise.resolve(assertions());}).then($DONE,$DONE);"
theorem headLine : verdict src_headLine = "unsupported" := by kernel_rfl

private def src_generatorLine := "class C { static async\n*m(){return 42;} #x; set #v(value){this.#x=value;} get #v(){return this.#x;} setX(value){this.#v=value;return this.#v;} } var c=new C(); assert(!Object.prototype.hasOwnProperty.call(c,'m')); assert(!Object.prototype.hasOwnProperty.call(C.prototype,'m')); verifyProperty(C,'m',{enumerable:false,configurable:true,writable:true,},{restore:true}); C.m().next().then(function(v){assert.sameValue(v.value,42);assert.sameValue(v.done,true);function assertions(){function $DONE(error){if(error){throw new Test262Error('Test262:AsyncTestFailure')}}assert.sameValue(c.setX(7),7);} return Promise.resolve(assertions());}).then($DONE,$DONE);"
theorem generatorLine : verdict src_generatorLine = "unsupported" := by kernel_rfl

private def src_entryASI := "class C { static async *m(){return\n42;} #x; set #v(value){this.#x=value;} get #v(){return this.#x;} setX(value){this.#v=value;return this.#v;} } var c=new C(); assert(!Object.prototype.hasOwnProperty.call(c,'m')); assert(!Object.prototype.hasOwnProperty.call(C.prototype,'m')); verifyProperty(C,'m',{enumerable:false,configurable:true,writable:true,},{restore:true}); C.m().next().then(function(v){assert.sameValue(v.value,42);assert.sameValue(v.done,true);function assertions(){function $DONE(error){if(error){throw new Test262Error('Test262:AsyncTestFailure')}}assert.sameValue(c.setX(7),7);} return Promise.resolve(assertions());}).then($DONE,$DONE);"
theorem entryASI : verdict src_entryASI = "unsupported" := by kernel_rfl

private def src_missingRestore := "class C { async m(){return 42;} #x; set #v(value){this.#x=value;} get #v(){return this.#x;} setX(value){this.#v=value;return this.#v;} } var c=new C(); assert(!Object.prototype.hasOwnProperty.call(c,'m')); assert.sameValue(c.m,C.prototype.m); verifyProperty(C.prototype,'m',{enumerable:false,configurable:true,writable:true,},{restore:false}); c.m().then(function(v){assert.sameValue(v,42);function assertions(){function $DONE(error){if(error){throw new Test262Error('Test262:AsyncTestFailure')}}assert.sameValue(c.setX(7),7);} return Promise.resolve(assertions());}).then($DONE,$DONE);"
theorem missingRestore : verdict src_missingRestore = "unsupported" := by kernel_rfl

private def src_wrongAttributes := "class C { static async *m(){return 42;} #x; set #v(value){this.#x=value;} get #v(){return this.#x;} setX(value){this.#v=value;return this.#v;} } var c=new C(); assert(!Object.prototype.hasOwnProperty.call(c,'m')); assert(!Object.prototype.hasOwnProperty.call(C.prototype,'m')); verifyProperty(C,'m',{enumerable:false,configurable:true,writable:false,},{restore:true}); C.m().next().then(function(v){assert.sameValue(v.value,42);assert.sameValue(v.done,true);function assertions(){function $DONE(error){if(error){throw new Test262Error('Test262:AsyncTestFailure')}}assert.sameValue(c.setX(7),7);} return Promise.resolve(assertions());}).then($DONE,$DONE);"
theorem wrongAttributes : verdict src_wrongAttributes = "unsupported" := by kernel_rfl

private def src_badReceiver := "class C { static async *m(){return 42;} #x; set #v(value){this.#x=value;} get #v(){return this.#x;} setX(value){this.#v=value;return this.#v;} } var c=new C(); assert(!Object.prototype.hasOwnProperty.call(c,'m')); assert(!Object.prototype.hasOwnProperty.call(C.prototype,'m')); verifyProperty(C,'m',{enumerable:false,configurable:true,writable:true,},{restore:true}); c.m().next().then(function(v){assert.sameValue(v.value,42);assert.sameValue(v.done,true);function assertions(){function $DONE(error){if(error){throw new Test262Error('Test262:AsyncTestFailure')}}assert.sameValue(c.setX(7),7);} return Promise.resolve(assertions());}).then($DONE,$DONE);"
theorem badReceiver : verdict src_badReceiver = "unsupported" := by kernel_rfl

private def src_noNext := "class C { static async *m(){return 42;} #x; set #v(value){this.#x=value;} get #v(){return this.#x;} setX(value){this.#v=value;return this.#v;} } var c=new C(); assert(!Object.prototype.hasOwnProperty.call(c,'m')); assert(!Object.prototype.hasOwnProperty.call(C.prototype,'m')); verifyProperty(C,'m',{enumerable:false,configurable:true,writable:true,},{restore:true}); C.m().then(function(v){assert.sameValue(v.value,42);assert.sameValue(v.done,true);function assertions(){function $DONE(error){if(error){throw new Test262Error('Test262:AsyncTestFailure')}}assert.sameValue(c.setX(7),7);} return Promise.resolve(assertions());}).then($DONE,$DONE);"
theorem noNext : verdict src_noNext = "unsupported" := by kernel_rfl

private def src_doneMismatch := "class C { static async *m(){return 42;} #x; set #v(value){this.#x=value;} get #v(){return this.#x;} setX(value){this.#v=value;return this.#v;} } var c=new C(); assert(!Object.prototype.hasOwnProperty.call(c,'m')); assert(!Object.prototype.hasOwnProperty.call(C.prototype,'m')); verifyProperty(C,'m',{enumerable:false,configurable:true,writable:true,},{restore:true}); C.m().next().then(function(v){assert.sameValue(v.value,42);assert.sameValue(v.done,false);function assertions(){function $DONE(error){if(error){throw new Test262Error('Test262:AsyncTestFailure')}}assert.sameValue(c.setX(7),7);} return Promise.resolve(assertions());}).then($DONE,$DONE);"
theorem doneMismatch : verdict src_doneMismatch = "unsupported" := by kernel_rfl

private def src_innerCompletion := "class C { async m(){return 42;} #x; set #v(value){this.#x=value;} get #v(){return this.#x;} setX(value){this.#v=value;return this.#v;} } var c=new C(); assert(!Object.prototype.hasOwnProperty.call(c,'m')); assert.sameValue(c.m,C.prototype.m); verifyProperty(C.prototype,'m',{enumerable:false,configurable:true,writable:true,},{restore:true}); c.m().then(function(v){assert.sameValue(v,42);function assertions(){function $DONE(error){$DONE();if(error){throw new Test262Error('Test262:AsyncTestFailure')}}assert.sameValue(c.setX(7),7);} return Promise.resolve(assertions());}).then($DONE,$DONE);"
theorem innerCompletion : verdict src_innerCompletion = "unsupported" := by kernel_rfl

private def src_shadowCaptured := "var v=Symbol(); var C=class { async *m(){return 42;} [x]=17; }; var c=new C(); assert(!Object.prototype.hasOwnProperty.call(c,'m')); assert.sameValue(c.m,C.prototype.m); verifyProperty(C.prototype,'m',{enumerable:false,configurable:true,writable:true,},{restore:true}); c.m().next().then(function(v){assert.sameValue(v.value,42);assert.sameValue(v.done,true);function assertions(){function $DONE(error){if(error){throw new Test262Error('Test262:AsyncTestFailure')}}verifyProperty(c,x,{enumerable:true,configurable:true,writable:true,value:17});} return Promise.resolve(assertions());}).then($DONE,$DONE);"
theorem shadowCaptured : verdict src_shadowCaptured = "unsupported" := by kernel_rfl

private def src_wrongCatch := "class C { async m(){return 42;} #x; set #v(value){this.#x=value;} get #v(){return this.#x;} setX(value){this.#v=value;return this.#v;} } var c=new C(); assert(!Object.prototype.hasOwnProperty.call(c,'m')); assert.sameValue(c.m,C.prototype.m); verifyProperty(C.prototype,'m',{enumerable:false,configurable:true,writable:true,},{restore:true}); c.m().then(function(v){assert.sameValue(v,42);function assertions(){function $DONE(error){if(error){throw new Test262Error('Test262:AsyncTestFailure')}}assert.sameValue(c.setX(7),7);} return Promise.resolve(assertions());}).then($DONE);"
theorem wrongCatch : verdict src_wrongCatch = "unsupported" := by kernel_rfl

private def src_noPromise := "class C { static async *m(){return 42;} #x; set #v(value){this.#x=value;} get #v(){return this.#x;} setX(value){this.#v=value;return this.#v;} } var c=new C(); assert(!Object.prototype.hasOwnProperty.call(c,'m')); assert(!Object.prototype.hasOwnProperty.call(C.prototype,'m')); verifyProperty(C,'m',{enumerable:false,configurable:true,writable:true,},{restore:true}); C.m().next().then(function(v){assert.sameValue(v.value,42);assert.sameValue(v.done,true);function assertions(){function $DONE(error){if(error){throw new Test262Error('Test262:AsyncTestFailure')}}assert.sameValue(c.setX(7),7);} return assertions();}).then($DONE,$DONE);"
theorem noPromise : verdict src_noPromise = "unsupported" := by kernel_rfl

private def src_callbackASI := "class C { async m(){return 42;} #x; set #v(value){this.#x=value;} get #v(){return this.#x;} setX(value){this.#v=value;return this.#v;} } var c=new C(); assert(!Object.prototype.hasOwnProperty.call(c,'m')); assert.sameValue(c.m,C.prototype.m); verifyProperty(C.prototype,'m',{enumerable:false,configurable:true,writable:true,},{restore:true}); c.m().then(function(v){assert.sameValue(v,42);function assertions(){function $DONE(error){if(error){throw new Test262Error('Test262:AsyncTestFailure')}}assert.sameValue(c.setX(7),7);} return\nPromise.resolve(assertions());}).then($DONE,$DONE);"
theorem callbackASI : verdict src_callbackASI = "unsupported" := by kernel_rfl

private def src_throwASI := "class C { async m(){return 42;} #x; set #v(value){this.#x=value;} get #v(){return this.#x;} setX(value){this.#v=value;return this.#v;} } var c=new C(); assert(!Object.prototype.hasOwnProperty.call(c,'m')); assert.sameValue(c.m,C.prototype.m); verifyProperty(C.prototype,'m',{enumerable:false,configurable:true,writable:true,},{restore:true}); c.m().then(function(v){assert.sameValue(v,42);function assertions(){function $DONE(error){if(error){throw\nnew Test262Error('Test262:AsyncTestFailure')}}assert.sameValue(c.setX(7),7);} return Promise.resolve(assertions());}).then($DONE,$DONE);"
theorem throwASI : verdict src_throwASI = "unsupported" := by kernel_rfl

private def src_forgedThrow := "class C { async m(){return 42;} #x; set #v(value){this.#x=value;} get #v(){return this.#x;} setX(value){this.#v=value;return this.#v;} } var c=new C(); assert(!Object.prototype.hasOwnProperty.call(c,'m')); assert.sameValue(c.m,C.prototype.m); verifyProperty(C.prototype,'m',{enumerable:false,configurable:true,writable:true,},{restore:true}); c.m().then(function(v){assert.sameValue(v,42);function assertions(){function $DONE(error){if(error){throw new Test262Error('Test262:AsyncTestComplete')}}assert.sameValue(c.setX(7),7);} return Promise.resolve(assertions());}).then($DONE,$DONE);"
theorem forgedThrow : verdict src_forgedThrow = "unsupported" := by kernel_rfl

private def src_reserved := "class C { asy\\u006Ec m(){return 42;} #x; set #v(value){this.#x=value;} get #v(){return this.#x;} setX(value){this.#v=value;return this.#v;} } var c=new C(); assert(!Object.prototype.hasOwnProperty.call(c,'m')); assert.sameValue(c.m,C.prototype.m); verifyProperty(C.prototype,'m',{enumerable:false,configurable:true,writable:true,},{restore:true}); c.m().then(function(v){assert.sameValue(v,42);function assertions(){function $DONE(error){if(error){throw new Test262Error('Test262:AsyncTestFailure')}}assert.sameValue(c.setX(7),7);} return Promise.resolve(assertions());}).then($DONE,$DONE);"
theorem reserved : verdict src_reserved = "unsupported" := by kernel_rfl

private def src_implicitAsyncCall := "class C { async m(){return 42;} #x; set #v(value){this.#x=value;} get #v(){return this.#x;} setX(value){this.m();return this.#v;} } var c=new C(); assert(!Object.prototype.hasOwnProperty.call(c,'m')); assert.sameValue(c.m,C.prototype.m); verifyProperty(C.prototype,'m',{enumerable:false,configurable:true,writable:true,},{restore:true}); c.m().then(function(v){assert.sameValue(v,42);function assertions(){function $DONE(error){if(error){throw new Test262Error('Test262:AsyncTestFailure')}}assert.sameValue(c.setX(7),7);} return Promise.resolve(assertions());}).then($DONE,$DONE);"
theorem implicitAsyncCall : verdict src_implicitAsyncCall = "unsupported" := by kernel_rfl

private def src_inlineAsyncCall := "class C { async m(){return 42;} #x; set #v(value){this.#x=value;} get #v(){return this.#x;} setX(value){this.#v=value;return this.#v;} } var c=new C(); assert(!Object.prototype.hasOwnProperty.call(c,'m')); assert.sameValue(c.m,C.prototype.m); verifyProperty(C.prototype,'m',{enumerable:false,configurable:true,writable:true,},{restore:true}); c.m().then(function(v){assert.sameValue(v,42);function assertions(){function $DONE(error){if(error){throw new Test262Error('Test262:AsyncTestFailure')}}assert.sameValue(c.m(),42);} return Promise.resolve(assertions());}).then($DONE,$DONE);"
theorem inlineAsyncCall : verdict src_inlineAsyncCall = "unsupported" := by kernel_rfl

private def src_duplicateName := "class C { async m(){return 42;} #x; #x; set #v(value){this.#x=value;} get #v(){return this.#x;} setX(value){this.#v=value;return this.#v;} } var c=new C(); assert(!Object.prototype.hasOwnProperty.call(c,'m')); assert.sameValue(c.m,C.prototype.m); verifyProperty(C.prototype,'m',{enumerable:false,configurable:true,writable:true,},{restore:true}); c.m().then(function(v){assert.sameValue(v,42);function assertions(){function $DONE(error){if(error){throw new Test262Error('Test262:AsyncTestFailure')}}assert.sameValue(c.setX(7),7);} return Promise.resolve(assertions());}).then($DONE,$DONE);"
theorem duplicateName : verdict src_duplicateName = "unsupported" := by kernel_rfl

private def src_ignoredSuffix := "class C { static async m(){return 42;} static *#f(value){yield * value;} static get f(){return this.#f;} } var c=new C(); assert(!Object.prototype.hasOwnProperty.call(c,'m')); assert(!Object.prototype.hasOwnProperty.call(C.prototype,'m')); verifyProperty(C,'m',{enumerable:false,configurable:true,writable:true,},{restore:true}); C.m().then(function(v){assert.sameValue(v,42);function assertions(){function $DONE(error){if(error){throw new Test262Error('Test262:AsyncTestFailure')}}assert.sameValue(C.f([4]).next().value,4);} return Promise.resolve(assertions());}).then($DONE,$DONE);$DONE();"
theorem ignoredSuffix : verdict src_ignoredSuffix = "unsupported" := by kernel_rfl

private def src_extraHelper := "var x=Symbol(); var C=class { async *m(){return 42;} [x]=17; }; var c=new C(); assert(!Object.prototype.hasOwnProperty.call(c,'m')); assert.sameValue(c.m,C.prototype.m); verifyProperty(C.prototype,'m',{enumerable:false,configurable:true,writable:true,},{restore:true}); c.m().next().then(function(v){assert.sameValue(v.value,42);assert.sameValue(v.done,true);function assertions(){function $DONE(error){if(error){throw new Test262Error('Test262:AsyncTestFailure')}}verifyProperty(c,x,{enumerable:true,configurable:true,writable:true,value:17});$DONE();} return Promise.resolve(assertions());}).then($DONE,$DONE);"
theorem extraHelper : verdict src_extraHelper = "unsupported" := by kernel_rfl

private def src_unscoped := "class C { static async *m(){return 42;} #x; set #v(value){this.#x=value;} get #v(){return this.#x;} setX(value){this.#v=value;return this.#v;} } var c=new C(); assert(!Object.prototype.hasOwnProperty.call(c,'m')); assert(!Object.prototype.hasOwnProperty.call(C.prototype,'m')); verifyProperty(C,'m',{enumerable:false,configurable:true,writable:true,},{restore:true}); C.m().next().then(function(v){assert.sameValue(v.value,42);assert.sameValue(v.done,true);function tests(){function $DONE(error){if(error){throw new Test262Error('Test262:AsyncTestFailure')}}assert.sameValue(c.setX(7),7);} return Promise.resolve(assertions());}).then($DONE,$DONE);"
theorem unscoped : verdict src_unscoped = "unsupported" := by kernel_rfl

private def src_badRestorer := "var x=Symbol(); var C=class { async *m(){return 42;} [x]=17; }; var c=new C(); assert(!Object.prototype.hasOwnProperty.call(c,'m')); assert.sameValue(c.m,C.prototype.m); verifyProperty(C.prototype,'m',{enumerable:false,configurable:true,writable:true,},{restore:true,extra:4}); c.m().next().then(function(v){assert.sameValue(v.value,42);assert.sameValue(v.done,true);function assertions(){function $DONE(error){if(error){throw new Test262Error('Test262:AsyncTestFailure')}}verifyProperty(c,x,{enumerable:true,configurable:true,writable:true,value:17});} return Promise.resolve(assertions());}).then($DONE,$DONE);"
theorem badRestorer : verdict src_badRestorer = "unsupported" := by kernel_rfl

private def src_notDelegated := "class C { static async m(){return 42;} static *#f(value){yield value;} static get f(){return this.#f;} } var c=new C(); assert(!Object.prototype.hasOwnProperty.call(c,'m')); assert(!Object.prototype.hasOwnProperty.call(C.prototype,'m')); verifyProperty(C,'m',{enumerable:false,configurable:true,writable:true,},{restore:true}); C.m().then(function(v){assert.sameValue(v,42);function assertions(){function $DONE(error){if(error){throw new Test262Error('Test262:AsyncTestFailure')}}assert.sameValue(C.f([4]).next().value,4);} return Promise.resolve(assertions());}).then($DONE,$DONE);"
theorem notDelegated : verdict src_notDelegated = "unsupported" := by kernel_rfl

private def src_doubleNext := "class C { static async m(){return 42;} static *#f(value){yield * value;} static get f(){return this.#f;} } var c=new C(); assert(!Object.prototype.hasOwnProperty.call(c,'m')); assert(!Object.prototype.hasOwnProperty.call(C.prototype,'m')); verifyProperty(C,'m',{enumerable:false,configurable:true,writable:true,},{restore:true}); C.m().then(function(v){assert.sameValue(v,42);function assertions(){function $DONE(error){if(error){throw new Test262Error('Test262:AsyncTestFailure')}}assert.sameValue(C.f([4]).next().next().value,4);} return Promise.resolve(assertions());}).then($DONE,$DONE);"
theorem doubleNext : verdict src_doubleNext = "unsupported" := by kernel_rfl

theorem staleQueue :
    let s : Queue Unit := ⟨{},(),(),none,false⟩
    advance (fun _ v => some v) s .report = none := by rfl

theorem noDirectAdoption :
    let s : Ledger := ({} : Ledger).alloc
    s.settle 0 (.fulfilled (.promise 1)) = none := by rfl

theorem noDoubleReport :
    let s : Queue Unit := ⟨{},(),(),none,true⟩
    consume (fun _ v => some v) s .report undef = none := by rfl

theorem noPendingCompletion :
    let s : Queue Unit := ⟨({} : Ledger).alloc,(),(),none,true⟩
    s.complete = false := by rfl

end JsProof.Test262.AsyncElements.Tests

#print axioms JsProof.Test262.AsyncElements.Entry
#print axioms JsProof.Test262.AsyncElements.key
#print axioms JsProof.Test262.AsyncElements.Entry.target
#print axioms JsProof.Test262.AsyncElements.Entry.receiver
#print axioms JsProof.Test262.AsyncElements.Entry.request
#print axioms JsProof.Test262.AsyncElements.Entry.call
#print axioms JsProof.Test262.AsyncElements.Entry.member
#print axioms JsProof.Test262.AsyncElements.Entry.setup
#print axioms JsProof.Test262.AsyncElements.takeKinds
#print axioms JsProof.Test262.AsyncElements.sameLine
#print axioms JsProof.Test262.AsyncElements.entry
#print axioms JsProof.Test262.AsyncElements.targetKinds
#print axioms JsProof.Test262.AsyncElements.noOwn
#print axioms JsProof.Test262.AsyncElements.beforeCall
#print axioms JsProof.Test262.AsyncElements.callback
#print axioms JsProof.Test262.AsyncElements.finish
#print axioms JsProof.Test262.AsyncElements.Program
#print axioms JsProof.Test262.AsyncElements.Program.subject
#print axioms JsProof.Test262.AsyncElements.internal
#print axioms JsProof.Test262.AsyncElements.ordinary
#print axioms JsProof.Test262.AsyncElements.classStart
#print axioms JsProof.Test262.AsyncElements.privateDecl
#print axioms JsProof.Test262.AsyncElements.fieldRef
#print axioms JsProof.Test262.AsyncElements.compareStep
#print axioms JsProof.Test262.AsyncElements.assertionList
#print axioms JsProof.Test262.AsyncElements.parse
#print axioms JsProof.Test262.AsyncElements.unlikely
#print axioms JsProof.Test262.AsyncElements.methodSlot
#print axioms JsProof.Test262.AsyncElements.removed
#print axioms JsProof.Test262.AsyncElements.redefined
#print axioms JsProof.Test262.AsyncElements.Restored
#print axioms JsProof.Test262.AsyncElements.redefined_restores
#print axioms JsProof.Test262.AsyncElements.bindSome
#print axioms JsProof.Test262.AsyncElements.guardSome
#print axioms JsProof.Test262.AsyncElements.functionAt
#print axioms JsProof.Test262.AsyncElements.functionAt_slot
#print axioms JsProof.Test262.AsyncElements.Entry.restore
#print axioms JsProof.Test262.AsyncElements.Entry.Recovered
#print axioms JsProof.Test262.AsyncElements.Entry.recovered
#print axioms JsProof.Test262.AsyncElements.Job
#print axioms JsProof.Test262.AsyncElements.Ledger
#print axioms JsProof.Test262.AsyncElements.Queue
#print axioms JsProof.Test262.AsyncElements.launch
#print axioms JsProof.Test262.AsyncElements.operand
#print axioms JsProof.Test262.AsyncElements.undef
#print axioms JsProof.Test262.AsyncElements.defer
#print axioms JsProof.Test262.AsyncElements.beginAdoption
#print axioms JsProof.Test262.AsyncElements.consume
#print axioms JsProof.Test262.AsyncElements.advance
#print axioms JsProof.Test262.AsyncElements.advance_fifo
#print axioms JsProof.Test262.AsyncElements.schedule
#print axioms JsProof.Test262.AsyncElements.drain
#print axioms JsProof.Test262.AsyncElements.Runs
#print axioms JsProof.Test262.AsyncElements.drain_iff
#print axioms JsProof.Test262.AsyncElements.settled
#print axioms JsProof.Test262.AsyncElements.Queue.complete
#print axioms JsProof.Test262.AsyncElements.publish
#print axioms JsProof.Test262.AsyncElements.Delivery
#print axioms JsProof.Test262.AsyncElements.publish_iff
#print axioms JsProof.Test262.AsyncElements.publish_exact
#print axioms JsProof.Test262.AsyncElements.delivery_iff
#print axioms JsProof.Test262.AsyncElements.Delivery.deterministic
#print axioms JsProof.Test262.AsyncElements.Delivery.quiescent
#print axioms JsProof.Test262.AsyncElements.Return
#print axioms JsProof.Test262.AsyncElements.Entry.enter
#print axioms JsProof.Test262.AsyncElements.Entry.Entered
#print axioms JsProof.Test262.AsyncElements.Entry.enter_iff
#print axioms JsProof.Test262.AsyncElements.Entry.Entered.generator
#print axioms JsProof.Test262.AsyncElements.Assertions
#print axioms JsProof.Test262.AsyncElements.inspect
#print axioms JsProof.Test262.AsyncElements.Entry.observe
#print axioms JsProof.Test262.AsyncElements.Entry.Trace
#print axioms JsProof.Test262.AsyncElements.Entry.observe_iff
#print axioms JsProof.Test262.AsyncElements.Entry.Trace.effects
#print axioms JsProof.Test262.AsyncElements.Entry.Trace.deterministic
#print axioms JsProof.Test262.AsyncElements.Program.run
#print axioms JsProof.Test262.AsyncElements.Program.Success
#print axioms JsProof.Test262.AsyncElements.Program.run_iff
#print axioms JsProof.Test262.AsyncElements.Program.Success.effects
#print axioms JsProof.Test262.AsyncElements.Program.check
#print axioms JsProof.Test262.AsyncElements.Program.check_iff
#print axioms JsProof.Test262.AsyncElements.Extra
#print axioms JsProof.Test262.AsyncElements.Rich
#print axioms JsProof.Test262.AsyncElements.wrapperKind
#print axioms JsProof.Test262.AsyncElements.wrapperToken
#print axioms JsProof.Test262.AsyncElements.collect
#print axioms JsProof.Test262.AsyncElements.classPrefix
#print axioms JsProof.Test262.AsyncElements.checkList
#print axioms JsProof.Test262.AsyncElements.envelope
#print axioms JsProof.Test262.AsyncElements.fieldOnly
#print axioms JsProof.Test262.AsyncElements.fieldBody
#print axioms JsProof.Test262.AsyncElements.generatorBody
#print axioms JsProof.Test262.AsyncElements.rich
#print axioms JsProof.Test262.AsyncElements.checkFields
#print axioms JsProof.Test262.AsyncElements.checkPrivate
#print axioms JsProof.Test262.AsyncElements.Rich.run
#print axioms JsProof.Test262.AsyncElements.Rich.Success
#print axioms JsProof.Test262.AsyncElements.Rich.run_iff
#print axioms JsProof.Test262.AsyncElements.Rich.Success.fields
#print axioms JsProof.Test262.AsyncElements.Rich.Success.delegated
#print axioms JsProof.Test262.AsyncElements.Input
#print axioms JsProof.Test262.AsyncElements.File
#print axioms JsProof.Test262.AsyncElements.lexAll
#print axioms JsProof.Test262.AsyncElements.read
#print axioms JsProof.Test262.AsyncElements.File.method
#print axioms JsProof.Test262.AsyncElements.File.run
#print axioms JsProof.Test262.AsyncElements.File.Success
#print axioms JsProof.Test262.AsyncElements.File.run_iff
#print axioms JsProof.Test262.AsyncElements.File.check
#print axioms JsProof.Test262.AsyncElements.File.check_iff
#print axioms JsProof.Test262.AsyncElements.File.Success.unique
#print axioms JsProof.Test262.AsyncElements.Pass
#print axioms JsProof.Test262.AsyncElements.pass
#print axioms JsProof.Test262.AsyncElements.Pass.checked
#print axioms JsProof.Test262.AsyncElements.File.expected
#print axioms JsProof.Test262.AsyncElements.Receipt
#print axioms JsProof.Test262.AsyncElements.Entry.Trace.receipt
#print axioms JsProof.Test262.AsyncElements.File.Success.receipt
#print axioms JsProof.Test262.AsyncElements.schedule_counts
#print axioms JsProof.Test262.AsyncElements.Pass.completed
#print axioms JsProof.Test262.AsyncElements.Tests.privateAccess
#print axioms JsProof.Test262.AsyncElements.Tests.staticReturnAwait
#print axioms JsProof.Test262.AsyncElements.Tests.symbolic
#print axioms JsProof.Test262.AsyncElements.Tests.delegated
#print axioms JsProof.Test262.AsyncElements.Tests.wrongValue
#print axioms JsProof.Test262.AsyncElements.Tests.wrongGenValue
#print axioms JsProof.Test262.AsyncElements.Tests.wrongPrivate
#print axioms JsProof.Test262.AsyncElements.Tests.wrongBrand
#print axioms JsProof.Test262.AsyncElements.Tests.callbackThrows
#print axioms JsProof.Test262.AsyncElements.Tests.wrongField
#print axioms JsProof.Test262.AsyncElements.Tests.afterDelete
#print axioms JsProof.Test262.AsyncElements.Tests.wrongDelegated
#print axioms JsProof.Test262.AsyncElements.Tests.headLine
#print axioms JsProof.Test262.AsyncElements.Tests.generatorLine
#print axioms JsProof.Test262.AsyncElements.Tests.entryASI
#print axioms JsProof.Test262.AsyncElements.Tests.missingRestore
#print axioms JsProof.Test262.AsyncElements.Tests.wrongAttributes
#print axioms JsProof.Test262.AsyncElements.Tests.badReceiver
#print axioms JsProof.Test262.AsyncElements.Tests.noNext
#print axioms JsProof.Test262.AsyncElements.Tests.doneMismatch
#print axioms JsProof.Test262.AsyncElements.Tests.innerCompletion
#print axioms JsProof.Test262.AsyncElements.Tests.shadowCaptured
#print axioms JsProof.Test262.AsyncElements.Tests.wrongCatch
#print axioms JsProof.Test262.AsyncElements.Tests.noPromise
#print axioms JsProof.Test262.AsyncElements.Tests.callbackASI
#print axioms JsProof.Test262.AsyncElements.Tests.throwASI
#print axioms JsProof.Test262.AsyncElements.Tests.forgedThrow
#print axioms JsProof.Test262.AsyncElements.Tests.reserved
#print axioms JsProof.Test262.AsyncElements.Tests.implicitAsyncCall
#print axioms JsProof.Test262.AsyncElements.Tests.inlineAsyncCall
#print axioms JsProof.Test262.AsyncElements.Tests.duplicateName
#print axioms JsProof.Test262.AsyncElements.Tests.ignoredSuffix
#print axioms JsProof.Test262.AsyncElements.Tests.extraHelper
#print axioms JsProof.Test262.AsyncElements.Tests.unscoped
#print axioms JsProof.Test262.AsyncElements.Tests.badRestorer
#print axioms JsProof.Test262.AsyncElements.Tests.notDelegated
#print axioms JsProof.Test262.AsyncElements.Tests.doubleNext
#print axioms JsProof.Test262.AsyncElements.Tests.staleQueue
#print axioms JsProof.Test262.AsyncElements.Tests.noDirectAdoption
#print axioms JsProof.Test262.AsyncElements.Tests.noDoubleReport
#print axioms JsProof.Test262.AsyncElements.Tests.noPendingCompletion
