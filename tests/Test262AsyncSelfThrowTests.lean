import Test262AsyncSelfThrow
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.AsyncSelfThrow.Tests

open JsProof.Values


def inspect (mode : Bool) (s : String) := ((lex s).toOption.bind parse).map (approved mode)

example : inspect false "asyncTest(async function(){var caught=false;const p=assert.throwsAsync(Error,function(){return Promise.reject(new TypeError());});assert(p instanceof Promise);try{await p;}catch(err){caught=true;assert.sameValue(err.constructor,Test262Error,\"c\"+err.constructor.name+\"!\");}finally{assert(caught,\"f\");}});" = some true := by kernel_rfl
example : inspect false "var intrinsicTypeError=TypeError;asyncTest(async function(){function TypeError(){}var caught=false;var p=assert.throwsAsync(TypeError,async function(){throw new TypeError();},\"d\");assert(p instanceof Promise);await p; p=assert.throwsAsync(intrinsicTypeError,async function(){throw new TypeError();});assert(p instanceof Promise);try{await p;}catch(err){caught=true;assert.sameValue(err.constructor,Test262Error,\"c\"+err.constructor.name+\"!\");}finally{assert(caught,\"f\");}caught=false; p=assert.throwsAsync(TypeError,async function(){throw new intrinsicTypeError();});assert(p instanceof Promise);try{await p;}catch(err){caught=true;assert.sameValue(err.constructor,Test262Error,\"c\"+err.constructor.name+\"!\");}finally{assert(caught,\"f\");}})" = some true := by kernel_rfl
example : inspect true "asyncTest(async function(){var intrinsicTypeError=TypeError;var caught=false;var realmGlobal=$262.createRealm().global;const p=assert.throwsAsync(TypeError,async function(){throw new realmGlobal.TypeError();});assert(p instanceof Promise);try{await p;}catch(err){caught=true;assert.sameValue(err.constructor,Test262Error,\"c\"+err.constructor.name+\"!\");}finally{assert(caught,\"f\");}});" = some true := by kernel_rfl
example : inspect false "async function checkRejects(func){var caught=false;const p=assert.throwsAsync(Test262Error,func);assert(p instanceof Promise,\"p\");try{await p;}catch(e){caught=true;assert.sameValue(e.constructor,Test262Error,\"c\");}finally{assert(caught,\"x\"+func);}}asyncTest(async function(){await checkRejects(function(){return {then:function(){throw new Error();},};});await checkRejects(function(){throw new Error();});});" = some true := by kernel_rfl
example : inspect false "async function checkRejects(func){var caught=false;const p=assert.throwsAsync(Test262Error,func);assert(p instanceof Promise,\"p\");try{await p;}catch(e){caught=true;assert.sameValue(e.constructor,Test262Error,\"c\");}finally{assert(caught,\"x\"+func);}}asyncTest(async function(){await checkRejects();await checkRejects(10);await checkRejects({then:function(res,rej){res(true);},});await checkRejects(function(){return {then:undefined};});await checkRejects(function(){});});" = some true := by kernel_rfl
example : inspect false "function MyError(){}asyncTest(async function(){const p=assert.throwsAsync(MyError,function(){return Promise.reject(new MyError());});assert(p instanceof Promise);await p;});" = some true := by kernel_rfl
example : inspect false "asyncTest(async function(){const p=assert.throwsAsync(URIError,async function(){throw new URIError();});assert(p instanceof Promise);await p;});" = some true := by kernel_rfl
example : inspect false "asyncTest(async function(){var caught=false;const p=assert.throwsAsync();assert(p instanceof Promise);try{await p;}catch(err){caught=true;assert.sameValue(err.constructor,Test262Error,\"c\"+err.constructor.name+\"!\");}finally{assert(caught,\"f\");}});" = some true := by kernel_rfl
example : inspect false "asyncTest(async function(){var caught=false;const p=assert.throwsAsync(function(){});assert(p instanceof Promise);try{await p;}catch(err){caught=true;assert.sameValue(err.constructor,Test262Error,\"c\"+err.constructor.name+\"!\");}finally{assert(caught,\"f\");}});" = some true := by kernel_rfl
example : inspect false "asyncTest(async function(){var caught=false;const p=assert.throwsAsync(Error,async function(){});assert(p instanceof Promise);try{await p;}catch(err){caught=true;assert.sameValue(err.constructor,Test262Error,\"c\"+err.constructor.name+\"!\");}finally{assert(caught,\"f\");}});" = some true := by kernel_rfl
example : inspect false "asyncTest(async function(){var caught=false;const p=assert.throwsAsync(Error,Promise.resolve(new Error('msg')));assert(p instanceof Promise);try{await p;}catch(err){caught=true;assert.sameValue(err.constructor,Test262Error,\"c\"+err.constructor.name+\"!\");}finally{assert(caught,\"f\");}});" = some true := by kernel_rfl
example : inspect false "asyncTest(async function(){var caught=false;const p=assert.throwsAsync(Error,async function(){throw 3;});assert(p instanceof Promise);try{await p;}catch(err){caught=true;assert.sameValue(err.constructor,Test262Error,\"c\"+err.constructor.name+\"!\");}finally{assert(caught,\"f\");}});" = some true := by kernel_rfl
example : inspect false "asyncTest(async function(){var caught=false;const p=assert.throwsAsync(Error,async function(){throw null;});assert(p instanceof Promise);try{await p;}catch(err){caught=true;assert.sameValue(err.constructor,Test262Error,\"c\"+err.constructor.name+\"!\");}finally{assert(caught,\"f\");}});" = some true := by kernel_rfl
example : inspect false "asyncTest(async function(){var caught=false;const p=assert.throwsAsync(Error,function(){return Promise.reject(new Error());});assert(p instanceof Promise);try{await p;}catch(err){caught=true;assert.sameValue(err.constructor,Test262Error,\"c\"+err.constructor.name+\"!\");}finally{assert(caught,\"f\");}});" = some false := by kernel_rfl
example : inspect false "var intrinsicTypeError=TypeError;asyncTest(async function(){function TypeError(){}var caught=false;var p=assert.throwsAsync(TypeError,async function(){throw new TypeError();},\"d\");assert(p instanceof Promise);await p; p=assert.throwsAsync(intrinsicTypeError,async function(){throw new TypeError();});assert(p instanceof Promise);try{await p;}catch(err){caught=true;assert.sameValue(err.constructor,Test262Error,\"c\"+err.constructor.name+\"!\");}finally{assert(caught,\"f\");} p=assert.throwsAsync(TypeError,async function(){throw new intrinsicTypeError();});assert(p instanceof Promise);try{await p;}catch(err){caught=true;assert.sameValue(err.constructor,Test262Error,\"c\"+err.constructor.name+\"!\");}finally{assert(caught,\"f\");}})" = none := by kernel_rfl
example : inspect false "asyncTest(async function(){var intrinsicTypeError=TypeError;var caught=false;var realmGlobal=$262.createRealm().global;const p=assert.throwsAsync(TypeError,async function(){throw new realmGlobal.TypeError();});assert(p instanceof Promise);try{await p;}catch(err){caught=true;assert.sameValue(err.constructor,Test262Error,\"c\"+err.constructor.name+\"!\");}finally{assert(caught,\"f\");}});" = some false := by kernel_rfl
example : inspect true "asyncTest(async function(){const p=assert.throwsAsync(URIError,async function(){throw new URIError();});assert(p instanceof Promise);await p;});" = some false := by kernel_rfl
example : inspect false "asyncTest(async function(){const p=assert.throwsAsync(URIError,async function(){throw\nnew URIError();});assert(p instanceof Promise);await p;});" = none := by kernel_rfl
example : inspect false "async function checkRejects(func){var caught=false;const p=assert.throwsAsync(Test262Error,func);assert(p instanceof Promise,\"p\");try{await p;}catch(e){caught=true;assert.sameValue(e.constructor,Test262Error,\"c\");}finally{assert(caught,\"x\"+func);}}asyncTest(async function(){await checkRejects(function(){return\n{then:function(){throw new Error();},};});await checkRejects(function(){throw new Error();});});" = none := by kernel_rfl
example : inspect false "asyncTest(async function(){const p=assert.throwsAsync(URIError,async function(){throw new URIError();});assert(p instanceof Promise);await p;});x" = none := by kernel_rfl
example : inspect false "asyncTest(async function(){const p=assert.throwsAsync(URIError,async function(){throw new Error();});assert(p instanceof Promise);await p;});" = some false := by kernel_rfl
example : inspect false "function MyError(){}asyncTest(async function(){const p=assert.throwsAsync(Error,function(){return Promise.reject(new MyError());});assert(p instanceof Promise);await p;});" = some false := by kernel_rfl

end JsProof.Test262.AsyncSelfThrow.Tests

#print axioms JsProof.Test262.AsyncSelfThrow.lex
#print axioms JsProof.Test262.AsyncSelfThrow.Scope
#print axioms JsProof.Test262.AsyncSelfThrow.setup
#print axioms JsProof.Test262.AsyncSelfThrow.inner
#print axioms JsProof.Test262.AsyncSelfThrow.otherRealm
#print axioms JsProof.Test262.AsyncSelfThrow.Body
#print axioms JsProof.Test262.AsyncSelfThrow.Arg
#print axioms JsProof.Test262.AsyncSelfThrow.Request
#print axioms JsProof.Test262.AsyncSelfThrow.Check
#print axioms JsProof.Test262.AsyncSelfThrow.Trial
#print axioms JsProof.Test262.AsyncSelfThrow.Program
#print axioms JsProof.Test262.AsyncSelfThrow.Target
#print axioms JsProof.Test262.AsyncSelfThrow.Reason
#print axioms JsProof.Test262.AsyncSelfThrow.message
#print axioms JsProof.Test262.AsyncSelfThrow.Verdict
#print axioms JsProof.Test262.AsyncSelfThrow.judge
#print axioms JsProof.Test262.AsyncSelfThrow.matching
#print axioms JsProof.Test262.AsyncSelfThrow.collision
#print axioms JsProof.Test262.AsyncSelfThrow.Label
#print axioms JsProof.Test262.AsyncSelfThrow.State
#print axioms JsProof.Test262.AsyncSelfThrow.thenObject
#print axioms JsProof.Test262.AsyncSelfThrow.callableThen
#print axioms JsProof.Test262.AsyncSelfThrow.hasMethod
#print axioms JsProof.Test262.AsyncSelfThrow.asPromise
#print axioms JsProof.Test262.AsyncSelfThrow.result
#print axioms JsProof.Test262.AsyncSelfThrow.construct
#print axioms JsProof.Test262.AsyncSelfThrow.link
#print axioms JsProof.Test262.AsyncSelfThrow.failure
#print axioms JsProof.Test262.AsyncSelfThrow.classify
#print axioms JsProof.Test262.AsyncSelfThrow.adopt
#print axioms JsProof.Test262.AsyncSelfThrow.transfer
#print axioms JsProof.Test262.AsyncSelfThrow.linked
#print axioms JsProof.Test262.AsyncSelfThrow.adopting
#print axioms JsProof.Test262.AsyncSelfThrow.pending_stays
#print axioms JsProof.Test262.AsyncSelfThrow.Actual
#print axioms JsProof.Test262.AsyncSelfThrow.Input
#print axioms JsProof.Test262.AsyncSelfThrow.actual
#print axioms JsProof.Test262.AsyncSelfThrow.prepare
#print axioms JsProof.Test262.AsyncSelfThrow.Invocation
#print axioms JsProof.Test262.AsyncSelfThrow.native
#print axioms JsProof.Test262.AsyncSelfThrow.invoke
#print axioms JsProof.Test262.AsyncSelfThrow.process
#print axioms JsProof.Test262.AsyncSelfThrow.executor
#print axioms JsProof.Test262.AsyncSelfThrow.Opened
#print axioms JsProof.Test262.AsyncSelfThrow.launch
#print axioms JsProof.Test262.AsyncSelfThrow.launched
#print axioms JsProof.Test262.AsyncSelfThrow.then_exception
#print axioms JsProof.Test262.AsyncSelfThrow.diagnostic
#print axioms JsProof.Test262.AsyncSelfThrow.onError
#print axioms JsProof.Test262.AsyncSelfThrow.cleanup
#print axioms JsProof.Test262.AsyncSelfThrow.attempt
#print axioms JsProof.Test262.AsyncSelfThrow.handler
#print axioms JsProof.Test262.AsyncSelfThrow.caught
#print axioms JsProof.Test262.AsyncSelfThrow.caught_execution
#print axioms JsProof.Test262.AsyncSelfThrow.observe
#print axioms JsProof.Test262.AsyncSelfThrow.accepted
#print axioms JsProof.Test262.AsyncSelfThrow.proceed
#print axioms JsProof.Test262.AsyncSelfThrow.begin
#print axioms JsProof.Test262.AsyncSelfThrow.resume
#print axioms JsProof.Test262.AsyncSelfThrow.done
#print axioms JsProof.Test262.AsyncSelfThrow.run
#print axioms JsProof.Test262.AsyncSelfThrow.Execution
#print axioms JsProof.Test262.AsyncSelfThrow.executed
#print axioms JsProof.Test262.AsyncSelfThrow.Runs
#print axioms JsProof.Test262.AsyncSelfThrow.approved
#print axioms JsProof.Test262.AsyncSelfThrow.complete
#print axioms JsProof.Test262.AsyncSelfThrow.approved_iff
#print axioms JsProof.Test262.AsyncSelfThrow.observed
#print axioms JsProof.Test262.AsyncSelfThrow.Decode.Read
#print axioms JsProof.Test262.AsyncSelfThrow.Decode.path
#print axioms JsProof.Test262.AsyncSelfThrow.Decode.thrown
#print axioms JsProof.Test262.AsyncSelfThrow.Decode.plain
#print axioms JsProof.Test262.AsyncSelfThrow.Decode.callback
#print axioms JsProof.Test262.AsyncSelfThrow.Decode.arguments
#print axioms JsProof.Test262.AsyncSelfThrow.Decode.helper
#print axioms JsProof.Test262.AsyncSelfThrow.Decode.done
#print axioms JsProof.Test262.AsyncSelfThrow.Decode.awaited
#print axioms JsProof.Test262.AsyncSelfThrow.Decode.mark
#print axioms JsProof.Test262.AsyncSelfThrow.Decode.tryBlock
#print axioms JsProof.Test262.AsyncSelfThrow.Decode.test
#print axioms JsProof.Test262.AsyncSelfThrow.Decode.endTest
#print axioms JsProof.Test262.AsyncSelfThrow.Decode.checked
#print axioms JsProof.Test262.AsyncSelfThrow.Decode.helperBody
#print axioms JsProof.Test262.AsyncSelfThrow.Decode.sequence
#print axioms JsProof.Test262.AsyncSelfThrow.Decode.capture
#print axioms JsProof.Test262.AsyncSelfThrow.Decode.plainTest
#print axioms JsProof.Test262.AsyncSelfThrow.parse
#print axioms JsProof.Test262.AsyncSelfThrow.Pass
#print axioms JsProof.Test262.AsyncSelfThrow.verified
#print axioms JsProof.Test262.AsyncSelfThrow.Pass.replay
