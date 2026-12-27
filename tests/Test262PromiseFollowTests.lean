import Test262Reflexivity
import Test262PromiseFollow
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.PromiseFollow.Tests

private def verdict (src : String) : String := Id.run do
  let .ok input := lexAll src | return "unsupported"
  let some f := parse input | return "unsupported"
  if check f then return "passed"
  return "failed"

private def src_nested := "var expectedThis=(function(){return this;})();var resolveCount=0;var thisValue,args;var P=function(executor){return new Promise(function(){executor(function(){resolveCount+=1;},function(){thisValue=this;args=arguments;});});};Promise.reject.call(P,24601);assert.sameValue(resolveCount,0);assert.sameValue(thisValue,expectedThis);assert.sameValue(args[0],24601);"
theorem nested : verdict src_nested = "passed" := by kernel_rfl

private def src_resolveThrow := "var P=function(executor){return new Promise(function(){executor(function(){throw new Test262Error();},function(){});});};assert.throws(Test262Error,function(){Promise.resolve.call(P);});"
theorem resolveThrow : verdict src_resolveThrow = "passed" := by kernel_rfl

private def src_rejectThrow := "var P=function(executor){return new Promise(function(){executor(function(){},function(){throw new Test262Error();});});};assert.throws(Test262Error,function(){Promise.reject.call(P);});"
theorem rejectThrow : verdict src_rejectThrow = "passed" := by kernel_rfl

private def src_rejectThrowArg := "var P=function(executor){return new Promise(function(){executor(function(){},function(){throw new Test262Error();});});};assert.throws(Test262Error,function(){Promise.reject.call(P,'x');});"
theorem rejectThrowArg : verdict src_rejectThrowArg = "passed" := by kernel_rfl

private def src_bothThrow := "var P=function(executor){return new Promise(function(){executor(function(){throw new Test262Error();},function(){throw new Test262Error();});});};assert.throws(Test262Error,function(){Promise.reject.call(P,null);});"
theorem bothThrow : verdict src_bothThrow = "passed" := by kernel_rfl

private def src_opposite := "var P=function(executor){return new Promise(function(){executor(function(){throw new Test262Error();},function(){});});};assert.throws(Test262Error,function(){Promise.reject.call(P);});"
theorem opposite : verdict src_opposite = "failed" := by kernel_rfl

private def src_skip := "var P=function(executor){return new Promise(function(){executor(function(){},function(){});});};assert.throws(Test262Error,function(){Promise.resolve.call(P);});"
theorem skip : verdict src_skip = "failed" := by kernel_rfl

private def src_increment := "var expectedThis=(function(){return this;})();var resolveCount=0;var thisValue,args;var P=function(executor){return new Promise(function(){executor(function(){resolveCount+=1;},function(){throw new Test262Error();});});};Promise.resolve.call(P);assert.sameValue(resolveCount,1);"
theorem increment : verdict src_increment = "passed" := by kernel_rfl

private def src_double := "var expectedThis=(function(){return this;})();var resolveCount=0;var thisValue,args;var P=function(executor){return new Promise(function(){executor(function(){resolveCount+=1;thisValue=this;args=arguments;},function(){throw new Test262Error();});});};Promise.resolve.call(P);assert.sameValue(resolveCount,1);assert.sameValue(args.length,1);assert.sameValue(args[0],undefined);"
theorem double : verdict src_double = "passed" := by kernel_rfl

private def src_omission := "var expectedThis=(function(){return this;})();var resolveCount=0;var thisValue,args;var P=function(executor){return new Promise(function(){executor(function(){},function(){thisValue=this;args=arguments;});});};Promise.reject.call(P);assert.sameValue(args.length,1);assert.sameValue(args[0],undefined);"
theorem omission : verdict src_omission = "passed" := by kernel_rfl

private def src_omittedResolve := "var expectedThis=(function(){return this;})();var resolveCount=0;var thisValue,args;var P=function(executor){return new Promise(function(){executor(function(){thisValue=this;args=arguments;},function(){});});};Promise.resolve.call(P);assert.sameValue(args.length,1);assert.sameValue(args[0],undefined);"
theorem omittedResolve : verdict src_omittedResolve = "passed" := by kernel_rfl

private def src_afterThrow := "var expectedThis=(function(){return this;})();var resolveCount=0;var thisValue,args;var P=function(executor){return new Promise(function(){executor(function(){throw new Test262Error();},function(){resolveCount+=1;});});};assert.throws(Test262Error,function(){Promise.resolve.call(P);});assert.sameValue(resolveCount,0);assert.sameValue(typeof args,'undefined');"
theorem afterThrow : verdict src_afterThrow = "passed" := by kernel_rfl

private def src_argsType := "var expectedThis=(function(){return this;})();var resolveCount=0;var thisValue,args;var P=function(executor){return new Promise(function(){executor(function(){resolveCount+=1;},function(){thisValue=this;args=arguments;});});};Promise.reject.call(P,24601);assert.sameValue(typeof args,'object');"
theorem argsType : verdict src_argsType = "passed" := by kernel_rfl

private def src_negativeZero := "var expectedThis=(function(){return this;})();var resolveCount=0;var thisValue,args;var P=function(executor){return new Promise(function(){executor(function(){resolveCount+=1;},function(){thisValue=this;args=arguments;});});};Promise.reject.call(P,-0);assert.sameValue(args[0],-0);"
theorem negativeZero : verdict src_negativeZero = "passed" := by kernel_rfl

private def src_zeroSign := "var expectedThis=(function(){return this;})();var resolveCount=0;var thisValue,args;var P=function(executor){return new Promise(function(){executor(function(){resolveCount+=1;},function(){thisValue=this;args=arguments;});});};Promise.reject.call(P,-0);assert.sameValue(args[0],0);"
theorem zeroSign : verdict src_zeroSign = "failed" := by kernel_rfl

private def src_wrongCount := "var expectedThis=(function(){return this;})();var resolveCount=0;var thisValue,args;var P=function(executor){return new Promise(function(){executor(function(){resolveCount+=1;},function(){thisValue=this;args=arguments;});});};Promise.reject.call(P,24601);assert.sameValue(resolveCount,1);"
theorem wrongCount : verdict src_wrongCount = "failed" := by kernel_rfl

private def src_wrongLength := "var expectedThis=(function(){return this;})();var resolveCount=0;var thisValue,args;var P=function(executor){return new Promise(function(){executor(function(){resolveCount+=1;},function(){thisValue=this;args=arguments;});});};Promise.reject.call(P,24601);assert.sameValue(args.length,0);"
theorem wrongLength : verdict src_wrongLength = "failed" := by kernel_rfl

private def src_wrongInput := "var expectedThis=(function(){return this;})();var resolveCount=0;var thisValue,args;var P=function(executor){return new Promise(function(){executor(function(){resolveCount+=1;},function(){thisValue=this;args=arguments;});});};Promise.reject.call(P,24601);assert.sameValue(args[0],24602);"
theorem wrongInput : verdict src_wrongInput = "failed" := by kernel_rfl

private def src_wrongGlobal := "var expectedThis=(function(){return this;})();var resolveCount=0;var thisValue,args;var P=function(executor){return new Promise(function(){executor(function(){resolveCount+=1;},function(){thisValue=this;args=arguments;});});};Promise.reject.call(P,24601);assert.sameValue(thisValue,undefined);"
theorem wrongGlobal : verdict src_wrongGlobal = "failed" := by kernel_rfl

private def src_wrongType := "var expectedThis=(function(){return this;})();var resolveCount=0;var thisValue,args;var P=function(executor){return new Promise(function(){executor(function(){resolveCount+=1;},function(){thisValue=this;args=arguments;});});};Promise.reject.call(P,24601);assert.sameValue(typeof args,'function');"
theorem wrongType : verdict src_wrongType = "failed" := by kernel_rfl

private def src_direct := "var expectedThisValue=(function(){return this;}());var callCount=0;var object={};var thisValue,args;Promise.resolve.call(function(executor){function resolve(v){callCount+=1;thisValue=this;args=arguments;}executor(resolve,Test262Error.thrower);assert.sameValue(callCount,0);},object);assert.sameValue(callCount,1);assert.sameValue(args[0],object);assert.sameValue(thisValue,expectedThisValue);"
theorem direct : verdict src_direct = "passed" := by kernel_rfl

private def src_directArgs := "var expectedThisValue=(function(){return this;}());var callCount=0;var object={};var thisValue,args;Promise.resolve.call(function(executor){function resolve(v){callCount+=1;thisValue=this;args=arguments;}executor(resolve,Test262Error.thrower);assert.sameValue(callCount,0);},object);assert.sameValue(args.length,1);assert.sameValue(typeof args,'object');"
theorem directArgs : verdict src_directArgs = "passed" := by kernel_rfl

private def src_earlyCheck := "var expectedThisValue=(function(){return this;}());var callCount=0;var object={};var thisValue,args;Promise.resolve.call(function(executor){function resolve(v){callCount+=1;thisValue=this;args=arguments;}executor(resolve,Test262Error.thrower);assert.sameValue(callCount,1);},object);assert.sameValue(callCount,1);assert.sameValue(args[0],object);assert.sameValue(thisValue,expectedThisValue);"
theorem earlyCheck : verdict src_earlyCheck = "failed" := by kernel_rfl

private def src_lateCheck := "var expectedThisValue=(function(){return this;}());var callCount=0;var object={};var thisValue,args;Promise.resolve.call(function(executor){function resolve(v){callCount+=1;thisValue=this;args=arguments;}executor(resolve,Test262Error.thrower);assert.sameValue(callCount,0);},object);assert.sameValue(callCount,0);assert.sameValue(args[0],object);assert.sameValue(thisValue,expectedThisValue);"
theorem lateCheck : verdict src_lateCheck = "failed" := by kernel_rfl

private def src_objectIdentity := "var expectedThisValue=(function(){return this;}());var callCount=0;var object={};var thisValue,args;Promise.resolve.call(function(executor){function resolve(v){callCount+=1;thisValue=this;args=arguments;}executor(resolve,Test262Error.thrower);assert.sameValue(callCount,0);},object);assert.sameValue(args[0],null);"
theorem objectIdentity : verdict src_objectIdentity = "failed" := by kernel_rfl

private def src_receiverMismatch := "var expectedThisValue=(function(){return this;}());var callCount=0;var object={};var thisValue,args;Promise.resolve.call(function(executor){function resolve(v){callCount+=1;thisValue=this;args=arguments;}executor(resolve,Test262Error.thrower);assert.sameValue(callCount,0);},object);assert.sameValue(thisValue,null);"
theorem receiverMismatch : verdict src_receiverMismatch = "failed" := by kernel_rfl

private def src_blank := "var expectedThisValue=(function(){return this;}());var callCount=0;var object={};var thisValue,args;Promise.resolve.call(function(executor){function resolve(v){callCount+=1;thisValue=this;args=arguments;}executor(resolve,Test262Error.thrower);assert.sameValue(callCount,0);},object);"
theorem blank : verdict src_blank = "unsupported" := by kernel_rfl

private def src_missingSetup := "Promise.resolve.call(P);assert.sameValue(resolveCount,1);"
theorem missingSetup : verdict src_missingSetup = "unsupported" := by kernel_rfl

private def src_missingCounter := "var P=function(executor){return new Promise(function(){executor(function(){resolveCount+=1;},function(){throw new Test262Error();});});};assert.throws(Test262Error,function(){Promise.resolve.call(P);});"
theorem missingCounter : verdict src_missingCounter = "unsupported" := by kernel_rfl

private def src_wrongCtor := "var expectedThisValue=(function(){return this;}());var callCount=0;var object={};var thisValue,args;Promise.resolve.apply(function(executor){function resolve(v){callCount+=1;thisValue=this;args=arguments;}executor(resolve,Test262Error.thrower);assert.sameValue(callCount,0);},object);assert.sameValue(callCount,1);assert.sameValue(args[0],object);assert.sameValue(thisValue,expectedThisValue);"
theorem wrongCtor : verdict src_wrongCtor = "unsupported" := by kernel_rfl

private def src_wrongExecutor := "var expectedThisValue=(function(){return this;}());var callCount=0;var object={};var thisValue,args;Promise.resolve.call(function(executor){function resolve(v){callCount+=1;thisValue=this;args=arguments;}executor(other,Test262Error.thrower);assert.sameValue(callCount,0);},object);assert.sameValue(callCount,1);assert.sameValue(args[0],object);assert.sameValue(thisValue,expectedThisValue);"
theorem wrongExecutor : verdict src_wrongExecutor = "unsupported" := by kernel_rfl

private def src_switched := "var expectedThisValue=(function(){return this;}());var callCount=0;var object={};var thisValue,args;Promise.resolve.call(function(executor){function resolve(v){callCount+=1;thisValue=this;args=arguments;}executor(Test262Error.thrower,resolve);assert.sameValue(callCount,0);},object);assert.sameValue(callCount,1);assert.sameValue(args[0],object);assert.sameValue(thisValue,expectedThisValue);"
theorem switched : verdict src_switched = "unsupported" := by kernel_rfl

private def src_wrongThrower := "var expectedThisValue=(function(){return this;}());var callCount=0;var object={};var thisValue,args;Promise.resolve.call(function(executor){function resolve(v){callCount+=1;thisValue=this;args=arguments;}executor(resolve,Test262Error.prototype);assert.sameValue(callCount,0);},object);assert.sameValue(callCount,1);assert.sameValue(args[0],object);assert.sameValue(thisValue,expectedThisValue);"
theorem wrongThrower : verdict src_wrongThrower = "unsupported" := by kernel_rfl

private def src_secondCall := "var expectedThisValue=(function(){return this;}());var callCount=0;var object={};var thisValue,args;Promise.resolve.call(function(executor){function resolve(v){callCount+=1;thisValue=this;args=arguments;}executor();executor(resolve,Test262Error.thrower);assert.sameValue(callCount,0);},object);assert.sameValue(callCount,1);assert.sameValue(args[0],object);assert.sameValue(thisValue,expectedThisValue);"
theorem secondCall : verdict src_secondCall = "unsupported" := by kernel_rfl

private def src_wrongSlot := "var expectedThisValue=(function(){return this;}());var callCount=0;var object={};var thisValue,args;Promise.resolve.call(function(executor){function resolve(v){callCount+=1;thisValue=this;args=arguments;}executor(resolve,Test262Error.thrower);assert.sameValue(callCount,0);},object);assert.sameValue(callCount,1);assert.sameValue(args[1],object);assert.sameValue(thisValue,expectedThisValue);"
theorem wrongSlot : verdict src_wrongSlot = "unsupported" := by kernel_rfl

private def src_wrongName := "var expectedThisValue=(function(){return this;}());var callCount=0;var object={};var thisValue,args;Promise.resolve.call(function(executor){function resolve(v){callCount+=1;thisValue=this;args=arguments;}executor(resolve,Test262Error.thrower);assert.sameValue(callCount,0);},object);assert.sameValue(callCount,1);assert.sameValue(args[0],other);assert.sameValue(thisValue,expectedThisValue);"
theorem wrongName : verdict src_wrongName = "unsupported" := by kernel_rfl

private def src_extraWrite := "var expectedThisValue=(function(){return this;}());var callCount=0;var object={};var thisValue,args;Promise.resolve.call(function(executor){function resolve(v){callCount+=1;thisValue=this;args=arguments;}executor(resolve,Test262Error.thrower);assert.sameValue(callCount,0);},object);assert.sameValue(callCount,1);assert.sameValue(args[0],object);assert.sameValue(thisValue,expectedThisValue);callCount=0;"
theorem extraWrite : verdict src_extraWrite = "unsupported" := by kernel_rfl

private def src_returnLF := "var expectedThisValue=(function(){return\nthis;}());var callCount=0;var object={};var thisValue,args;Promise.resolve.call(function(executor){function resolve(v){callCount+=1;thisValue=this;args=arguments;}executor(resolve,Test262Error.thrower);assert.sameValue(callCount,0);},object);assert.sameValue(callCount,1);assert.sameValue(args[0],object);assert.sameValue(thisValue,expectedThisValue);"
theorem returnLF : verdict src_returnLF = "unsupported" := by kernel_rfl

private def src_returnPromiseLF := "var P=function(executor){return/*\n*/new Promise(function(){executor(function(){throw new Test262Error();},function(){});});};assert.throws(Test262Error,function(){Promise.resolve.call(P);});"
theorem returnPromiseLF : verdict src_returnPromiseLF = "unsupported" := by kernel_rfl

private def src_throwLF := "var P=function(executor){return new Promise(function(){executor(function(){throw\nnew Test262Error();},function(){});});};assert.throws(Test262Error,function(){Promise.resolve.call(P);});"
theorem throwLF : verdict src_throwLF = "unsupported" := by kernel_rfl

private def src_directive := "var expectedThis=(function(){return this;})();var resolveCount=0;var thisValue,args;var P=function(executor){return new Promise(function(){executor(function(){resolveCount+=1;},function(){'use strict';thisValue=this;args=arguments;});});};Promise.reject.call(P,24601);assert.sameValue(thisValue,expectedThis);"
theorem directive : verdict src_directive = "unsupported" := by kernel_rfl

private def src_method := "var expectedThis=(function(){return this;})();var resolveCount=0;var thisValue,args;var P=function(executor){return new Promise(function(){executor(function(){resolveCount+=1;},function(){thisValue=this;args=arguments;});});};Promise.then.call(P,24601);assert.sameValue(resolveCount,0);"
theorem method : verdict src_method = "unsupported" := by kernel_rfl

private def src_invalidCatch := "var P=function(executor){return new Promise(function(){executor(function(){throw new Test262Error();},function(){});});};assert.throws(TypeError,function(){Promise.resolve.call(P);});"
theorem invalidCatch : verdict src_invalidCatch = "unsupported" := by kernel_rfl

private def src_duplicate := "var P=function(executor){return new Promise(function(){executor(function(){throw new Test262Error();},function(){});});};var P=function(executor){return new Promise(function(){executor(function(){throw new Test262Error();},function(){});});};assert.throws(Test262Error,function(){Promise.resolve.call(P);});"
theorem duplicate : verdict src_duplicate = "unsupported" := by kernel_rfl

private def src_newPromiseArg := "var expectedThis=(function(){return this;})();var resolveCount=0;var thisValue,args;var P=function(executor){return new Promise(function(){executor(function(){resolveCount+=1;},function(){thisValue=this;args=arguments;});});};Promise.reject.call(P,new Promise(function(){}));assert.sameValue(resolveCount,0);"
theorem newPromiseArg : verdict src_newPromiseArg = "unsupported" := by kernel_rfl

end JsProof.Test262.PromiseFollow.Tests

#print axioms JsProof.Test262.PromiseFollow.V
#print axioms JsProof.Test262.PromiseFollow.World
#print axioms JsProof.Test262.PromiseFollow.Memory
#print axioms JsProof.Test262.PromiseFollow.Tokens
#print axioms JsProof.Test262.PromiseFollow.Reader
#print axioms JsProof.Test262.PromiseFollow.lexAll
#print axioms JsProof.Test262.PromiseFollow.Method
#print axioms JsProof.Test262.PromiseFollow.Input
#print axioms JsProof.Test262.PromiseFollow.Body
#print axioms JsProof.Test262.PromiseFollow.Callbacks
#print axioms JsProof.Test262.PromiseFollow.Callbacks.select
#print axioms JsProof.Test262.PromiseFollow.Factory
#print axioms JsProof.Test262.PromiseFollow.Factory.callbacks
#print axioms JsProof.Test262.PromiseFollow.Factory.beforeCheck
#print axioms JsProof.Test262.PromiseFollow.Term
#print axioms JsProof.Test262.PromiseFollow.Check
#print axioms JsProof.Test262.PromiseFollow.Program
#print axioms JsProof.Test262.PromiseFollow.Argument
#print axioms JsProof.Test262.PromiseFollow.Input.eval
#print axioms JsProof.Test262.PromiseFollow.Setup
#print axioms JsProof.Test262.PromiseFollow.setup
#print axioms JsProof.Test262.PromiseFollow.Setup.parameters
#print axioms JsProof.Test262.PromiseFollow.Ready
#print axioms JsProof.Test262.PromiseFollow.returned
#print axioms JsProof.Test262.PromiseFollow.provided
#print axioms JsProof.Test262.PromiseFollow.early
#print axioms JsProof.Test262.PromiseFollow.finish
#print axioms JsProof.Test262.PromiseFollow.Provided
#print axioms JsProof.Test262.PromiseFollow.early_iff
#print axioms JsProof.Test262.PromiseFollow.finish_iff
#print axioms JsProof.Test262.PromiseFollow.ready_callbacks
#print axioms JsProof.Test262.PromiseFollow.Body.binding
#print axioms JsProof.Test262.PromiseFollow.Body.ticks
#print axioms JsProof.Test262.PromiseFollow.Call
#print axioms JsProof.Test262.PromiseFollow.select
#print axioms JsProof.Test262.PromiseFollow.argsObject
#print axioms JsProof.Test262.PromiseFollow.Result
#print axioms JsProof.Test262.PromiseFollow.success
#print axioms JsProof.Test262.PromiseFollow.throwing
#print axioms JsProof.Test262.PromiseFollow.saved
#print axioms JsProof.Test262.PromiseFollow.invoke
#print axioms JsProof.Test262.PromiseFollow.Apply
#print axioms JsProof.Test262.PromiseFollow.apply_iff
#print axioms JsProof.Test262.PromiseFollow.Outcome
#print axioms JsProof.Test262.PromiseFollow.run
#print axioms JsProof.Test262.PromiseFollow.Runs
#print axioms JsProof.Test262.PromiseFollow.thenSome
#print axioms JsProof.Test262.PromiseFollow.run_iff
#print axioms JsProof.Test262.PromiseFollow.constructor_frame
#print axioms JsProof.Test262.PromiseFollow.Apply.ledger
#print axioms JsProof.Test262.PromiseFollow.Apply.effects
#print axioms JsProof.Test262.PromiseFollow.Runs.unique
#print axioms JsProof.Test262.PromiseFollow.Runs.dispatch
#print axioms JsProof.Test262.PromiseFollow.Runs.saved_value
#print axioms JsProof.Test262.PromiseFollow.Runs.wrapper
#print axioms JsProof.Test262.PromiseFollow.Runs.direct
#print axioms JsProof.Test262.PromiseFollow.Runs.omitted
#print axioms JsProof.Test262.PromiseFollow.Program.start
#print axioms JsProof.Test262.PromiseFollow.Term.read
#print axioms JsProof.Test262.PromiseFollow.Check.holds
#print axioms JsProof.Test262.PromiseFollow.succeeds
#print axioms JsProof.Test262.PromiseFollow.Program.accepts
#print axioms JsProof.Test262.PromiseFollow.Program.eval
#print axioms JsProof.Test262.PromiseFollow.Program.verify
#print axioms JsProof.Test262.PromiseFollow.check
#print axioms JsProof.Test262.PromiseFollow.successful_call
#print axioms JsProof.Test262.PromiseFollow.accepted_checks
#print axioms JsProof.Test262.PromiseFollow.Success
#print axioms JsProof.Test262.PromiseFollow.verify_iff
#print axioms JsProof.Test262.PromiseFollow.check_iff
#print axioms JsProof.Test262.PromiseFollow.Post
#print axioms JsProof.Test262.PromiseFollow.empty
#print axioms JsProof.Test262.PromiseFollow.Success.post
#print axioms JsProof.Test262.PromiseFollow.Success.unique
#print axioms JsProof.Test262.PromiseFollow.Read.method
#print axioms JsProof.Test262.PromiseFollow.Read.thisValue
#print axioms JsProof.Test262.PromiseFollow.Read.counter
#print axioms JsProof.Test262.PromiseFollow.Read.observed
#print axioms JsProof.Test262.PromiseFollow.Read.expectation
#print axioms JsProof.Test262.PromiseFollow.Read.claim
#print axioms JsProof.Test262.PromiseFollow.Read.claims
#print axioms JsProof.Test262.PromiseFollow.Read.capture
#print axioms JsProof.Test262.PromiseFollow.Read.callback
#print axioms JsProof.Test262.PromiseFollow.wrapper
#print axioms JsProof.Test262.PromiseFollow.staticCall
#print axioms JsProof.Test262.PromiseFollow.payload
#print axioms JsProof.Test262.PromiseFollow.nested
#print axioms JsProof.Test262.PromiseFollow.direct
#print axioms JsProof.Test262.PromiseFollow.parse
#print axioms JsProof.Test262.PromiseFollow.Pass
#print axioms JsProof.Test262.PromiseFollow.pass
#print axioms JsProof.Test262.PromiseFollow.Pass.checked
#print axioms JsProof.Test262.PromiseFollow.Pass.completed
#print axioms JsProof.Test262.PromiseFollow.Tests.nested
#print axioms JsProof.Test262.PromiseFollow.Tests.resolveThrow
#print axioms JsProof.Test262.PromiseFollow.Tests.rejectThrow
#print axioms JsProof.Test262.PromiseFollow.Tests.rejectThrowArg
#print axioms JsProof.Test262.PromiseFollow.Tests.bothThrow
#print axioms JsProof.Test262.PromiseFollow.Tests.opposite
#print axioms JsProof.Test262.PromiseFollow.Tests.skip
#print axioms JsProof.Test262.PromiseFollow.Tests.increment
#print axioms JsProof.Test262.PromiseFollow.Tests.double
#print axioms JsProof.Test262.PromiseFollow.Tests.omission
#print axioms JsProof.Test262.PromiseFollow.Tests.omittedResolve
#print axioms JsProof.Test262.PromiseFollow.Tests.afterThrow
#print axioms JsProof.Test262.PromiseFollow.Tests.argsType
#print axioms JsProof.Test262.PromiseFollow.Tests.negativeZero
#print axioms JsProof.Test262.PromiseFollow.Tests.zeroSign
#print axioms JsProof.Test262.PromiseFollow.Tests.wrongCount
#print axioms JsProof.Test262.PromiseFollow.Tests.wrongLength
#print axioms JsProof.Test262.PromiseFollow.Tests.wrongInput
#print axioms JsProof.Test262.PromiseFollow.Tests.wrongGlobal
#print axioms JsProof.Test262.PromiseFollow.Tests.wrongType
#print axioms JsProof.Test262.PromiseFollow.Tests.direct
#print axioms JsProof.Test262.PromiseFollow.Tests.directArgs
#print axioms JsProof.Test262.PromiseFollow.Tests.earlyCheck
#print axioms JsProof.Test262.PromiseFollow.Tests.lateCheck
#print axioms JsProof.Test262.PromiseFollow.Tests.objectIdentity
#print axioms JsProof.Test262.PromiseFollow.Tests.receiverMismatch
#print axioms JsProof.Test262.PromiseFollow.Tests.blank
#print axioms JsProof.Test262.PromiseFollow.Tests.missingSetup
#print axioms JsProof.Test262.PromiseFollow.Tests.missingCounter
#print axioms JsProof.Test262.PromiseFollow.Tests.wrongCtor
#print axioms JsProof.Test262.PromiseFollow.Tests.wrongExecutor
#print axioms JsProof.Test262.PromiseFollow.Tests.switched
#print axioms JsProof.Test262.PromiseFollow.Tests.wrongThrower
#print axioms JsProof.Test262.PromiseFollow.Tests.secondCall
#print axioms JsProof.Test262.PromiseFollow.Tests.wrongSlot
#print axioms JsProof.Test262.PromiseFollow.Tests.wrongName
#print axioms JsProof.Test262.PromiseFollow.Tests.extraWrite
#print axioms JsProof.Test262.PromiseFollow.Tests.returnLF
#print axioms JsProof.Test262.PromiseFollow.Tests.returnPromiseLF
#print axioms JsProof.Test262.PromiseFollow.Tests.throwLF
#print axioms JsProof.Test262.PromiseFollow.Tests.directive
#print axioms JsProof.Test262.PromiseFollow.Tests.method
#print axioms JsProof.Test262.PromiseFollow.Tests.invalidCatch
#print axioms JsProof.Test262.PromiseFollow.Tests.duplicate
#print axioms JsProof.Test262.PromiseFollow.Tests.newPromiseArg
