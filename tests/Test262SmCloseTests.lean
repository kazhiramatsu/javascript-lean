import Test262SmClose
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmClose.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example : inspect "function test(){var returnCalled=0;var returnCalledExpected=0;var nextCalled=0;var nextCalledExpected=0;var throwCalled=0;var throwCalledExpected=0;var iterable={};iterable[Symbol.iterator]=function(){return {next(){nextCalled++;return {done:false};},return(){returnCalled++;return {done:false,value:\"data\"};}};};function* y(){yield* iterable;}var g1=y();g1.next();var v1=g1.return(\"q\");assert.sameValue(v1.done,false);assert.sameValue(v1.value,\"data\");assert.sameValue(nextCalled,++nextCalledExpected);assert.sameValue(returnCalled,++returnCalledExpected);g1.next();assert.sameValue(nextCalled,++nextCalledExpected);}test();" = some true := by kernel_rfl
example : inspect "function test(){var returnCalled=0;var returnCalledExpected=0;var nextCalled=0;var nextCalledExpected=0;var throwCalled=0;var throwCalledExpected=0;var iterable={};iterable[Symbol.iterator]=function(){return {next(){nextCalled++;return {done:false};},return(){returnCalled++;return {done:true,value:\"ok\"};}};};function* y(){yield* iterable;}var g1=y();g1.next();var v1=g1.return(\"q\");assert.sameValue(v1.done,true);assert.sameValue(v1.value,\"ok\");assert.sameValue(returnCalled,++returnCalledExpected);assert.sameValue(nextCalled,++nextCalledExpected);g1.next();assert.sameValue(nextCalled,nextCalledExpected);}test();" = some true := by kernel_rfl
example : inspect "function test(){var returnCalled=0;var returnCalledExpected=0;var nextCalled=0;var nextCalledExpected=0;var throwCalled=0;var throwCalledExpected=0;var iterable={};iterable[Symbol.iterator]=function(){return {next(){return {done:false};},return(){returnCalled++;return 0;}};};function* y(){yield* iterable;}var g1=y();g1.next();assert.throws(TypeError,()=>g1.throw(\"x\"),\"primitive\");assert.sameValue(returnCalled,++returnCalledExpected);var g2=y();g2.next();assert.throws(TypeError,function(){g2.return(\"w\");});assert.sameValue(returnCalled,++returnCalledExpected);}test();" = some true := by kernel_rfl
example : inspect "function test(){var returnCalled=0;var returnCalledExpected=0;var nextCalled=0;var nextCalledExpected=0;var throwCalled=0;var throwCalledExpected=0;var iterable={};iterable[Symbol.iterator]=function(){return {next(){nextCalled++;return {done:false};},return(){returnCalled++;return {done:false,value:\"data\"};}};};function* y(){yield* iterable;}var g1=y();g1.next();assert.throws(TypeError,function(){g1.throw(\"s\");});assert.sameValue(returnCalled,++returnCalledExpected);assert.sameValue(nextCalled,++nextCalledExpected);g1.next();assert.sameValue(nextCalled,nextCalledExpected);iterable[Symbol.iterator]=function(){return {next(){nextCalled++;return {done:false};},return(){returnCalled++;throw \"err\";}};};var g2=y();g2.next();assertThrowsValue(function(){g2.return(\"r\");},\"err\");assert.sameValue(returnCalled,++returnCalledExpected);}test();" = some true := by kernel_rfl
example : inspect "function test(){var returnCalled=0;var returnCalledExpected=0;var nextCalled=0;var nextCalledExpected=0;var throwCalled=0;var throwCalledExpected=0;var iterable={};iterable[Symbol.iterator]=function(){return {next(){nextCalled++;return {done:false};},return(x){assert.sameValue(x,\"arg\");returnCalled++;return {done:true};}};};function* y(){yield* iterable;}var g1=y();g1.next();g1.return(\"arg\");assert.sameValue(returnCalled,++returnCalledExpected);iterable[Symbol.iterator]=function(){return {next(){nextCalled++;return {done:false};},throw(e){throwCalled++;throw e;},return(){returnCalled++;return {done:true};}};};var g2=y();g2.next();assertThrowsValue(function(){g2.throw(\"a\");},\"a\");assert.sameValue(throwCalled,++throwCalledExpected);assert.sameValue(returnCalled,returnCalledExpected);}test();" = some true := by kernel_rfl
example : inspect "function test(){var returnCalled=0;var returnCalledExpected=0;var nextCalled=0;var nextCalledExpected=0;var throwCalled=0;var throwCalledExpected=0;var iterable={};iterable[Symbol.iterator]=function(){return {next(){nextCalled++;return {done:false};},return(){returnCalled++;return {done:false,value:\"data\"};}};};function* y(){yield* iterable;}var g1=y();g1.next();var v1=g1.return(\"q\");assert.sameValue(v1.done,true);assert.sameValue(v1.value,\"data\");assert.sameValue(nextCalled,++nextCalledExpected);assert.sameValue(returnCalled,++returnCalledExpected);g1.next();assert.sameValue(nextCalled,++nextCalledExpected);}test();" = some false := by kernel_rfl
example : inspect "function test(){var returnCalled=0;var returnCalledExpected=0;var nextCalled=0;var nextCalledExpected=0;var throwCalled=0;var throwCalledExpected=0;var iterable={};iterable[Symbol.iterator]=function(){return {next(){nextCalled++;return {done:false};},return(){returnCalled++;return {done:true,value:\"ok\"};}};};function* y(){yield* iterable;}var g1=y();g1.next();var v1=g1.return(\"q\");assert.sameValue(v1.done,true);assert.sameValue(v1.value,\"ok\");assert.sameValue(returnCalled,++returnCalledExpected);assert.sameValue(nextCalled,++nextCalledExpected);g1.next();assert.sameValue(nextCalled,++nextCalledExpected);}test();" = some false := by kernel_rfl
example : inspect "function test(){var returnCalled=0;var returnCalledExpected=0;var nextCalled=0;var nextCalledExpected=0;var throwCalled=0;var throwCalledExpected=0;var iterable={};iterable[Symbol.iterator]=function(){return {next(){return {done:false};},return(){returnCalled++;return 0;}};};function* y(){yield* iterable;}var g1=y();g1.next();assert.throws(TypeError,()\n=>g1.throw(\"x\"),\"primitive\");assert.sameValue(returnCalled,++returnCalledExpected);var g2=y();g2.next();assert.throws(TypeError,function(){g2.return(\"w\");});assert.sameValue(returnCalled,++returnCalledExpected);}test();" = none := by kernel_rfl
example : inspect "function test(){var returnCalled=0;var returnCalledExpected=0;var nextCalled=0;var nextCalledExpected=0;var throwCalled=0;var throwCalledExpected=0;var iterable={};iterable[Symbol.iterator]=function(){return {next(){return {done:false};},return(){returnCalled++;return\n0;}};};function* y(){yield* iterable;}var g1=y();g1.next();assert.throws(TypeError,()=>g1.throw(\"x\"),\"primitive\");assert.sameValue(returnCalled,++returnCalledExpected);var g2=y();g2.next();assert.throws(TypeError,function(){g2.return(\"w\");});assert.sameValue(returnCalled,++returnCalledExpected);}test();" = none := by kernel_rfl
example : inspect "function test(){var returnCalled=0;var returnCalledExpected=0;var nextCalled=0;var nextCalledExpected=0;var throwCalled=0;var throwCalledExpected=0;var iterable={};iterable[Symbol.iterator]=function(){return {next(){nextCalled++;return {done:false};},return(){returnCalled++;return {done:false,value:\"data\"};}};};function* y(){yield* iterable;}var g1=y();g1.next();assert.throws(TypeError,function(){g1.throw(\"s\");});assert.sameValue(returnCalled,++returnCalledExpected);assert.sameValue(nextCalled,++nextCalledExpected);g1.next();assert.sameValue(nextCalled,nextCalledExpected);iterable[Symbol.iterator]=function(){return {next(){nextCalled++;return {done:false};},return(){returnCalled++;throw \"err\";}};};var g2=y();g2.next();assertThrowsValue(function(){g2.return(\"r\");},\"r\");assert.sameValue(returnCalled,++returnCalledExpected);}test();" = some false := by kernel_rfl
example : inspect "function test(){var returnCalled=0;var returnCalledExpected=0;var nextCalled=0;var nextCalledExpected=0;var throwCalled=0;var throwCalledExpected=0;var iterable={};iterable[Symbol.iterator]=function(){return {next(){nextCalled++;return {done:false};},return(x){assert.sameValue(x,\"arg\");returnCalled++;return {done:true};}};};function* y(){yield* iterable;}var g1=y();g1.next();g1.return(\"bad\");assert.sameValue(returnCalled,++returnCalledExpected);iterable[Symbol.iterator]=function(){return {next(){nextCalled++;return {done:false};},throw(e){throwCalled++;throw e;},return(){returnCalled++;return {done:true};}};};var g2=y();g2.next();assertThrowsValue(function(){g2.throw(\"a\");},\"a\");assert.sameValue(throwCalled,++throwCalledExpected);assert.sameValue(returnCalled,returnCalledExpected);}test();" = some false := by kernel_rfl
example : inspect "function test(){var returnCalled=0;var returnCalledExpected=0;var nextCalled=0;var nextCalledExpected=0;var throwCalled=0;var throwCalledExpected=0;var iterable={};iterable[Symbol.iterator]=function(){return {next(){nextCalled++;return {done:false};},return(x){assert.sameValue(x,\"arg\");returnCalled\n++;return {done:true};}};};function* y(){yield* iterable;}var g1=y();g1.next();g1.return(\"arg\");assert.sameValue(returnCalled,++returnCalledExpected);iterable[Symbol.iterator]=function(){return {next(){nextCalled++;return {done:false};},throw(e){throwCalled++;throw e;},return(){returnCalled++;return {done:true};}};};var g2=y();g2.next();assertThrowsValue(function(){g2.throw(\"a\");},\"a\");assert.sameValue(throwCalled,++throwCalledExpected);assert.sameValue(returnCalled,returnCalledExpected);}test();" = none := by kernel_rfl
example : inspect "function test(){var returnCalled=0;var returnCalledExpected=0;var nextCalled=0;var nextCalledExpected=0;var throwCalled=0;var throwCalledExpected=0;var iterable={};iterable[Symbol.iterator]=function(){return {next(){nextCalled++;return {done:false};},return(x){assert.sameValue(x,\"arg\");returnCalled++;return {done:true};}};};function* y(){yield* iterable;}var g1=y();g1.next();g1.return(\"arg\");assert.sameValue(returnCalled,++returnCalledExpected);iterable[Symbol.iterator]=function(){return {next(){nextCalled++;return {done:false};},throw(e){throwCalled++;throw e;},return(){returnCalled++;return {done:true};}};};var g2=y();g2.next();assertThrowsValue(function(){g1.throw(\"a\");},\"a\");assert.sameValue(throwCalled,++throwCalledExpected);assert.sameValue(returnCalled,returnCalledExpected);}test();" = none := by kernel_rfl

end JsProof.Test262.SmClose.Tests

#print axioms JsProof.Test262.SmClose.Counts
#print axioms JsProof.Test262.SmClose.Counts.read
#print axioms JsProof.Test262.SmClose.Counts.bump
#print axioms JsProof.Test262.SmClose.increment
#print axioms JsProof.Test262.SmClose.Release
#print axioms JsProof.Test262.SmClose.Factory
#print axioms JsProof.Test262.SmClose.string
#print axioms JsProof.Test262.SmClose.optional
#print axioms JsProof.Test262.SmClose.returned
#print axioms JsProof.Test262.SmClose.fetched
#print axioms JsProof.Test262.SmClose.host
#print axioms JsProof.Test262.SmClose.checked_arg
#print axioms JsProof.Test262.SmClose.captured
#print axioms JsProof.Test262.SmClose.firstEvents
#print axioms JsProof.Test262.SmClose.advanced
#print axioms JsProof.Test262.SmClose.entered
#print axioms JsProof.Test262.SmClose.absent
#print axioms JsProof.Test262.SmClose.missing
#print axioms JsProof.Test262.SmClose.malformed_cleanup
#print axioms JsProof.Test262.SmClose.failing_cleanup
#print axioms JsProof.Test262.SmClose.available
#print axioms JsProof.Test262.SmClose.asked
#print axioms JsProof.Test262.SmClose.ret_false
#print axioms JsProof.Test262.SmClose.ret_true
#print axioms JsProof.Test262.SmClose.ret_throw
#print axioms JsProof.Test262.SmClose.ret_primitive
#print axioms JsProof.Test262.SmClose.Status
#print axioms JsProof.Test262.SmClose.Answer
#print axioms JsProof.Test262.SmClose.Check
#print axioms JsProof.Test262.SmClose.State
#print axioms JsProof.Test262.SmClose.Command
#print axioms JsProof.Test262.SmClose.Program
#print axioms JsProof.Test262.SmClose.accepted
#print axioms JsProof.Test262.SmClose.fields
#print axioms JsProof.Test262.SmClose.deliver
#print axioms JsProof.Test262.SmClose.Plan
#print axioms JsProof.Test262.SmClose.plan
#print axioms JsProof.Test262.SmClose.invoke
#print axioms JsProof.Test262.SmClose.Invoked
#print axioms JsProof.Test262.SmClose.invoke_iff
#print axioms JsProof.Test262.SmClose.closed
#print axioms JsProof.Test262.SmClose.continued
#print axioms JsProof.Test262.SmClose.expected
#print axioms JsProof.Test262.SmClose.step
#print axioms JsProof.Test262.SmClose.Did
#print axioms JsProof.Test262.SmClose.step_iff
#print axioms JsProof.Test262.SmClose.run
#print axioms JsProof.Test262.SmClose.Ran
#print axioms JsProof.Test262.SmClose.run_iff
#print axioms JsProof.Test262.SmClose.initial
#print axioms JsProof.Test262.SmClose.Runs
#print axioms JsProof.Test262.SmClose.approved
#print axioms JsProof.Test262.SmClose.approved_iff
#print axioms JsProof.Test262.SmClose.lex
#print axioms JsProof.Test262.SmClose.count
#print axioms JsProof.Test262.SmClose.initCounter
#print axioms JsProof.Test262.SmClose.update
#print axioms JsProof.Test262.SmClose.head
#print axioms JsProof.Test262.SmClose.readRelease
#print axioms JsProof.Test262.SmClose.factory
#print axioms JsProof.Test262.SmClose.generator
#print axioms JsProof.Test262.SmClose.send
#print axioms JsProof.Test262.SmClose.probe
#print axioms JsProof.Test262.SmClose.retaining
#print axioms JsProof.Test262.SmClose.ignored
#print axioms JsProof.Test262.SmClose.readCount
#print axioms JsProof.Test262.SmClose.pull
#print axioms JsProof.Test262.SmClose.tailCalls
#print axioms JsProof.Test262.SmClose.trial
#print axioms JsProof.Test262.SmClose.endTrial
#print axioms JsProof.Test262.SmClose.rest
#print axioms JsProof.Test262.SmClose.parse
#print axioms JsProof.Test262.SmClose.Pass
#print axioms JsProof.Test262.SmClose.verified
#print axioms JsProof.Test262.SmClose.Pass.replay
