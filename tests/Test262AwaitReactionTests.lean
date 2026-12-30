import Test262AwaitReaction
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.AwaitReaction.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example : invoke 0 .raise (.object 9) (arguments 3) = none := by kernel_rfl
example : invoke 0 (.deliver 4) receiver [.resolve 2,.reject 3] = none := by kernel_rfl
example : dispatch 4 0 .raise receiver = some abrupt := by kernel_rfl
example : dispatch 4 0 .raise reason = none := by kernel_rfl
example : (driver .raised).check 2 = false := by kernel_rfl
example : (driver .rejected).check 2 = true := by kernel_rfl
example : (driver (.delivered 5 6)).check 8 = false := by kernel_rfl
example : (driver (.delivered 5 5)).check 3 = true := by kernel_rfl
example : (driver (.postfix 1000000 1000000 1000001)).check 2 = false := by kernel_rfl
example : ((driver (.postfix 6 5 7)).run 2).map (fun s => s.data.reports)
    = some [[.testError 0]] := by kernel_rfl
example : ((driver (.postfix 6 5 7)).run 2).map (fun s => s.data.comparisons)
    = some [.same (numeric 6) (numeric 5)] := by kernel_rfl

example : inspect "async /*test*/function foo(){var thenable={then:77};var res=await thenable;assert.sameValue(res,thenable);}asyncTest(foo);" = some true := by kernel_rfl
example : inspect "var error={};var thenable={then:function(resolve,reject){throw error;}}\nasync /*test*/function foo(){var caught=false;try{await thenable;}catch(e){caught=true;assert.sameValue(e,error);}assert(caught);}asyncTest(foo);" = some true := by kernel_rfl
example : inspect "var thenable={then:function(resolve,reject){resolve(73);}}\nasync /*test*/function foo(){assert.sameValue(await thenable,73);}asyncTest(foo);" = some true := by kernel_rfl
example : inspect "async /*test*/function foo(){var err={};var caught=false;try{await Promise.reject(err);}catch(e){caught=true;assert.sameValue(e,err);}assert(caught);}asyncTest(foo);" = some true := by kernel_rfl
example : inspect "async /*test*/function foo(){let x=4;let y=await Promise.resolve(11)*x\nassert.sameValue(y,44);}asyncTest(foo);" = some true := by kernel_rfl
example : inspect "async /*test*/function foo(){let x=8;let y=await x++;assert.sameValue(y,8);assert.sameValue(x,9);}asyncTest(foo);" = some true := by kernel_rfl
example : inspect "async /*test*/function foo(){let x='saved';let shouldNotBeAwaited={then:function(onFulfilled){x='entered';Promise.resolve().then(onFulfilled);}};// check\nawait false||shouldNotBeAwaited;assert.sameValue(x,'saved');}asyncTest(foo);" = some true := by kernel_rfl
example : inspect "async /*test*/function foo(){var thenable={then:77};var res=await thenable;assert.sameValue(res,res);}asyncTest(foo);" = none := by kernel_rfl
example : inspect "var error={};var thenable={then:function(resolve,reject){throw\nerror;}}\nasync /*test*/function foo(){var caught=false;try{await thenable;}catch(e){caught=true;assert.sameValue(e,error);}assert(caught);}asyncTest(foo);" = none := by kernel_rfl
example : inspect "var error={};var thenable={then:function(resolve,reject){throw error;}}\nasync /*test*/function foo(){var caught=false;try{await thenable;}catch(e){caught=true;assert.sameValue(e,thenable);}assert(caught);}asyncTest(foo);" = none := by kernel_rfl
example : inspect "var error={};var thenable={then:function(resolve,reject){throw error;}}async /*test*/function foo(){var caught=false;try{await thenable;}catch(e){caught=true;assert.sameValue(e,error);}assert(caught);}asyncTest(foo);" = none := by kernel_rfl
example : inspect "var error={};var thenable={then:function(resolve,reject){reject(error);}}\nasync /*test*/function foo(){var caught=false;try{await thenable;}catch(e){caught=true;assert.sameValue(e,error);}assert(caught);}asyncTest(foo);" = none := by kernel_rfl
example : inspect "var thenable={then:function(resolve,reject){reject(73);}}\nasync /*test*/function foo(){assert.sameValue(await thenable,73);}asyncTest(foo);" = none := by kernel_rfl
example : inspect "var thenable={then:function(resolve,reject){resolve(74);}}\nasync /*test*/function foo(){assert.sameValue(await thenable,73);}asyncTest(foo);" = some false := by kernel_rfl
example : inspect "async /*test*/function foo(){var err={};var caught=false;try{await Promise.resolve(err);}catch(e){caught=true;assert.sameValue(e,err);}assert(caught);}asyncTest(foo);" = none := by kernel_rfl
example : inspect "async /*test*/function foo(){var err={};var caught=false;try{await Promise.reject(err);}catch(e){caught=false;assert.sameValue(e,err);}assert(caught);}asyncTest(foo);" = none := by kernel_rfl
example : inspect "async /*test*/function foo(){var err={};var caught=false;try{await Promise.reject(err);}catch(e){caught=true;assert.sameValue(e,err);}assert(caught);}foo();" = none := by kernel_rfl
example : inspect "async /*test*/function foo(){let x=4;let y=await Promise.resolve(11)*x assert.sameValue(y,44);}asyncTest(foo);" = none := by kernel_rfl
example : inspect "async /*test*/function foo(){let x=4;let y=await Promise.resolve(11)*x++\nassert.sameValue(y,44);}asyncTest(foo);" = none := by kernel_rfl
example : inspect "async /*test*/function foo(){let x=4;let y=await Promise.resolve(11)*x\nassert.sameValue(y,45);}asyncTest(foo);" = some false := by kernel_rfl
example : inspect "async /*test*/function foo(){let x=8;let y=await x/*\n*/++;assert.sameValue(y,8);assert.sameValue(x,9);}asyncTest(foo);" = none := by kernel_rfl
example : inspect "async /*test*/function foo(){let x=8;let y=await x+=1;assert.sameValue(y,8);assert.sameValue(x,9);}asyncTest(foo);" = none := by kernel_rfl
example : inspect "async /*test*/function foo(){let x=8;let y=await x++;assert.sameValue(y,8);assert.sameValue(x,8);}asyncTest(foo);" = some false := by kernel_rfl
example : inspect "async /*test*/function foo(){let x=8;let y=await x++;assert.sameValue(y,9);assert.sameValue(x,9);}asyncTest(foo);" = some false := by kernel_rfl
example : inspect "async /*test*/function foo(){let x='saved';let shouldNotBeAwaited={then:function(onFulfilled){x='entered';Promise.resolve().then(onFulfilled);}};// check\nawait false||=shouldNotBeAwaited;assert.sameValue(x,'saved');}asyncTest(foo);" = none := by kernel_rfl
example : inspect "async /*test*/function foo(){let x='saved';let shouldNotBeAwaited={then:function(onFulfilled){x='entered';Promise.resolve().then(onFulfilled);}};// check\nawait true||shouldNotBeAwaited;assert.sameValue(x,'saved');}asyncTest(foo);" = none := by kernel_rfl
example : inspect "async /*test*/function foo(){let x='saved';let shouldNotBeAwaited={then:function(onFulfilled){x='entered';Promise.resolve().then(onFulfilled);}};// check\nawait false||shouldNotBeAwaited;assert.sameValue(x,'entered');}asyncTest(foo);" = some false := by kernel_rfl
example : inspect "async\nfunction foo(){let x='saved';let shouldNotBeAwaited={then:function(onFulfilled){x='entered';Promise.resolve().then(onFulfilled);}};// check\nawait false||shouldNotBeAwaited;assert.sameValue(x,'saved');}asyncTest(foo);" = none := by kernel_rfl

end JsProof.Test262.AwaitReaction.Tests

#print axioms JsProof.Test262.AwaitReaction.Deferred.Batch
#print axioms JsProof.Test262.AwaitReaction.Deferred.Transition
#print axioms JsProof.Test262.AwaitReaction.Deferred.Driver
#print axioms JsProof.Test262.AwaitReaction.Deferred.issue
#print axioms JsProof.Test262.AwaitReaction.Deferred.appended
#print axioms JsProof.Test262.AwaitReaction.Deferred.issued
#print axioms JsProof.Test262.AwaitReaction.Deferred.send
#print axioms JsProof.Test262.AwaitReaction.Deferred.sent
#print axioms JsProof.Test262.AwaitReaction.Deferred.Driver.engine
#print axioms JsProof.Test262.AwaitReaction.Deferred.Driver.launch
#print axioms JsProof.Test262.AwaitReaction.Deferred.Driver.run
#print axioms JsProof.Test262.AwaitReaction.Deferred.Driver.valid
#print axioms JsProof.Test262.AwaitReaction.Deferred.Driver.check
#print axioms JsProof.Test262.AwaitReaction.Deferred.Execution
#print axioms JsProof.Test262.AwaitReaction.Deferred.Driver.Passes
#print axioms JsProof.Test262.AwaitReaction.Deferred.Driver.sound
#print axioms JsProof.Test262.AwaitReaction.Deferred.Driver.checked
#print axioms JsProof.Test262.AwaitReaction.Deferred.Driver.refute
#print axioms JsProof.Test262.AwaitReaction.Deferred.Execution.deterministic
#print axioms JsProof.Test262.AwaitReaction.Deferred.Execution.replay
#print axioms JsProof.Test262.AwaitReaction.Deferred.Execution.queue
#print axioms JsProof.Test262.AwaitReaction.Deferred.Execution.post
#print axioms JsProof.Test262.AwaitReaction.receiver
#print axioms JsProof.Test262.AwaitReaction.reason
#print axioms JsProof.Test262.AwaitReaction.numeric
#print axioms JsProof.Test262.AwaitReaction.abrupt
#print axioms JsProof.Test262.AwaitReaction.Handler
#print axioms JsProof.Test262.AwaitReaction.Member
#print axioms JsProof.Test262.AwaitReaction.Member.entry
#print axioms JsProof.Test262.AwaitReaction.Member.target
#print axioms JsProof.Test262.AwaitReaction.Member.store
#print axioms JsProof.Test262.AwaitReaction.fetched
#print axioms JsProof.Test262.AwaitReaction.error_identity
#print axioms JsProof.Test262.AwaitReaction.Operand
#print axioms JsProof.Test262.AwaitReaction.Resolution
#print axioms JsProof.Test262.AwaitReaction.resolve
#print axioms JsProof.Test262.AwaitReaction.Resolved
#print axioms JsProof.Test262.AwaitReaction.resolve_iff
#print axioms JsProof.Test262.AwaitReaction.Callback
#print axioms JsProof.Test262.AwaitReaction.arguments
#print axioms JsProof.Test262.AwaitReaction.Exit
#print axioms JsProof.Test262.AwaitReaction.invoke
#print axioms JsProof.Test262.AwaitReaction.apply
#print axioms JsProof.Test262.AwaitReaction.Handler.result
#print axioms JsProof.Test262.AwaitReaction.dispatch
#print axioms JsProof.Test262.AwaitReaction.dispatch_iff
#print axioms JsProof.Test262.AwaitReaction.suspend
#print axioms JsProof.Test262.AwaitReaction.deferred
#print axioms JsProof.Test262.AwaitReaction.immediate
#print axioms JsProof.Test262.AwaitReaction.Program
#print axioms JsProof.Test262.AwaitReaction.Check
#print axioms JsProof.Test262.AwaitReaction.Check.passed
#print axioms JsProof.Test262.AwaitReaction.Check.Valid
#print axioms JsProof.Test262.AwaitReaction.valid_iff
#print axioms JsProof.Test262.AwaitReaction.failed
#print axioms JsProof.Test262.AwaitReaction.verify
#print axioms JsProof.Test262.AwaitReaction.verified_all
#print axioms JsProof.Test262.AwaitReaction.asText
#print axioms JsProof.Test262.AwaitReaction.Pause
#print axioms JsProof.Test262.AwaitReaction.prepare
#print axioms JsProof.Test262.AwaitReaction.disjoin
#print axioms JsProof.Test262.AwaitReaction.handle
#print axioms JsProof.Test262.AwaitReaction.probes
#print axioms JsProof.Test262.AwaitReaction.caught_iff
#print axioms JsProof.Test262.AwaitReaction.Exact
#print axioms JsProof.Test262.AwaitReaction.exact_product
#print axioms JsProof.Test262.AwaitReaction.exact_postfix
#print axioms JsProof.Test262.AwaitReaction.or_value
#print axioms JsProof.Test262.AwaitReaction.Tag
#print axioms JsProof.Test262.AwaitReaction.Job
#print axioms JsProof.Test262.AwaitReaction.Ops
#print axioms JsProof.Test262.AwaitReaction.Data
#print axioms JsProof.Test262.AwaitReaction.Task
#print axioms JsProof.Test262.AwaitReaction.State
#print axioms JsProof.Test262.AwaitReaction.start
#print axioms JsProof.Test262.AwaitReaction.reportArgs
#print axioms JsProof.Test262.AwaitReaction.act
#print axioms JsProof.Test262.AwaitReaction.next
#print axioms JsProof.Test262.AwaitReaction.Program.outcome
#print axioms JsProof.Test262.AwaitReaction.Program.before
#print axioms JsProof.Test262.AwaitReaction.Program.history
#print axioms JsProof.Test262.AwaitReaction.equality
#print axioms JsProof.Test262.AwaitReaction.Program.expected
#print axioms JsProof.Test262.AwaitReaction.settled
#print axioms JsProof.Test262.AwaitReaction.settled_iff
#print axioms JsProof.Test262.AwaitReaction.Program.bounded
#print axioms JsProof.Test262.AwaitReaction.accept
#print axioms JsProof.Test262.AwaitReaction.driver
#print axioms JsProof.Test262.AwaitReaction.approved
#print axioms JsProof.Test262.AwaitReaction.path_identity
#print axioms JsProof.Test262.AwaitReaction.path_of_execution
#print axioms JsProof.Test262.AwaitReaction.Ended
#print axioms JsProof.Test262.AwaitReaction.approved_iff
#print axioms JsProof.Test262.AwaitReaction.no_early_success
#print axioms JsProof.Test262.AwaitReaction.extra
#print axioms JsProof.Test262.AwaitReaction.scan
#print axioms JsProof.Test262.AwaitReaction.lex
#print axioms JsProof.Test262.AwaitReaction.Scanned
#print axioms JsProof.Test262.AwaitReaction.scan_sound
#print axioms JsProof.Test262.AwaitReaction.scanned
#print axioms JsProof.Test262.AwaitReaction.small
#print axioms JsProof.Test262.AwaitReaction.same
#print axioms JsProof.Test262.AwaitReaction.endCall
#print axioms JsProof.Test262.AwaitReaction.comparison
#print axioms JsProof.Test262.AwaitReaction.enter
#print axioms JsProof.Test262.AwaitReaction.leave
#print axioms JsProof.Test262.AwaitReaction.object
#print axioms JsProof.Test262.AwaitReaction.method
#print axioms JsProof.Test262.AwaitReaction.caught
#print axioms JsProof.Test262.AwaitReaction.outside
#print axioms JsProof.Test262.AwaitReaction.disjunction
#print axioms JsProof.Test262.AwaitReaction.numberExpr
#print axioms JsProof.Test262.AwaitReaction.inside
#print axioms JsProof.Test262.AwaitReaction.parse
#print axioms JsProof.Test262.AwaitReaction.completed
#print axioms JsProof.Test262.AwaitReaction.operand_resolution
#print axioms JsProof.Test262.AwaitReaction.transient_rejection
#print axioms JsProof.Test262.AwaitReaction.launched
#print axioms JsProof.Test262.AwaitReaction.held
#print axioms JsProof.Test262.AwaitReaction.Observed
#print axioms JsProof.Test262.AwaitReaction.evaluated
#print axioms JsProof.Test262.AwaitReaction.Pass
#print axioms JsProof.Test262.AwaitReaction.verified
#print axioms JsProof.Test262.AwaitReaction.Pass.replay
