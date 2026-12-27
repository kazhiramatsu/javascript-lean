import Test262AsyncConstruct
import Test262AsyncConstructRealmScript
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.AsyncConstruct.Tests


private def defn := "var AsyncGeneratorFunction=Object.getPrototypeOf(async function*(){}).constructor;"
private def ok (src : String) := match lexAll src with
  | .ok ts => (parse ts).any checked
  | .error _ => false
private def result (value done handler : String) :=
  "iter.next().then(function(result){assert.sameValue(result.value," ++ value
  ++ ");assert.sameValue(result.done," ++ done ++ ")}).then(" ++ handler ++ ",$DONE)\n"
private def finalResult := result "undefined" "true" "$DONE"
private def add (declaration n : String) :=
  defn ++ "var g=AsyncGeneratorFunction(" ++ declaration ++ ");var iter=g(4,5);"
  ++ result n "false" "undefined" ++ finalResult
private def earlyScript (form later : String) :=
  defn ++ "AsyncGeneratorFunction('x=" ++ form ++ "');assert.throws(SyntaxError,function(){"
  ++ "AsyncGeneratorFunction('x=" ++ form ++ "','')});"
  ++ "var withinAsyncGenerator=async function*(){AsyncGeneratorFunction('x=" ++ later ++ "','')};"
  ++ "withinAsyncGenerator().next().then(function(){throw new Test262Error('bad')},"
  ++ "function(e){if(!(e instanceof SyntaxError)){throw new Test262Error('wrong '+e)}})"
  ++ ".then($DONE,$DONE)"

theorem addition : ok (add "'x','y','yield x+y;'" "9") = true := by kernel_rfl
theorem early_await : ok (earlyScript "await 2" "await 2") = true := by kernel_rfl

private def checkRealm (n : Nat) (src : String) := match lexAll src with
  | .ok ts => (Foreign.parseSource ts).any (Foreign.checkedFor n)
  | .error _ => false

private def makeRealm (name : String) := "var " ++ name ++ "=$262.createRealm().global;"
private def sample (source : String) := "newTarget.prototype=" ++ source
  ++ ";fn=Reflect.construct(AsyncGeneratorFunction,[],newTarget);"
  ++ "assert.sameValue(Object.getPrototypeOf(fn),OtherAsyncGeneratorFunction.prototype);"

private def across (seq : String) :=
  defn ++ makeRealm "other" ++ "var OtherAsyncGeneratorFunction=Object.getPrototypeOf("
  ++ "other.eval('(0,async function*(){})')).constructor;"
  ++ "var newTarget=new other.Function();var fn;" ++ seq

private def effectScript (code expected : String) :=
  makeRealm "realmA" ++ "realmA.calls=0;"
  ++ "var aAsyncGeneratorFunction=realmA.eval('(async function*(){})').constructor;"
  ++ "var aAsyncGeneratorPrototype=Object.getPrototypeOf(realmA.eval('(async function*(){})').prototype);"
  ++ makeRealm "realmB" ++ "var bAsyncGeneratorFunction=realmB.eval('(async function*(){})').constructor;"
  ++ "var newTarget=new realmB.Function();newTarget.prototype=null;"
  ++ "var fn=Reflect.construct(aAsyncGeneratorFunction,['" ++ code ++ "'],newTarget);"
  ++ "assert.sameValue(Object.getPrototypeOf(fn),bAsyncGeneratorFunction.prototype);"
  ++ "assert.sameValue(Object.getPrototypeOf(fn.prototype),aAsyncGeneratorPrototype);"
  ++ "var gen=fn();assert(gen instanceof realmA.Object);gen.next();"
  ++ "assert.sameValue(realmA.calls," ++ expected ++ ");"

theorem creator : checkRealm 2 (effectScript "calls+=4" "4") = true := by kernel_rfl
theorem primitive :
    checkRealm 1 (across (sample "Symbol()" ++ sample "3")) = true := by kernel_rfl

theorem early_yield : ok (earlyScript "yield" "yield") = true := by kernel_rfl
theorem no_mixed : ok (earlyScript "yield" "await 2") = false := by kernel_rfl
theorem no_unknown : ok (earlyScript "z" "z") = false := by kernel_rfl
theorem malformed : ok (earlyScript "await" "await") = false := by kernel_rfl
theorem wrong_add : ok (add "'x','y','yield x+y'" "8") = false := by kernel_rfl
theorem split : ok (add "'x,y','yield x+y;'" "9") = true := by kernel_rfl
theorem split_comment : ok (add "'x/*','*/y','yield x+y'" "9") = false := by kernel_rfl
theorem unsupported_newline :
    ok (add "'x','y','yield\\nx+y;'" "9") = false := by kernel_rfl
theorem no_cast : ok (add "'x','y','yield x+y;'" "'9'") = false := by kernel_rfl
theorem no_duplicate : ok (add "'x','x','yield x+y;'" "8") = false := by kernel_rfl
theorem empty : ok (defn ++ "var g=AsyncGeneratorFunction();var iter=g();" ++ finalResult) =
    true := by kernel_rfl
theorem construct : ok (defn ++ "var g=new AsyncGeneratorFunction();var iter=g();" ++ finalResult) =
    true := by kernel_rfl
theorem single :
    ok (defn ++ "var g=AsyncGeneratorFunction('yield 7');var iter=g();var result;"
      ++ result "7" "false" "undefined" ++ finalResult) = true := by kernel_rfl
theorem no_second :
    ok (defn ++ "var g=AsyncGeneratorFunction('yield 7');var iter=g();"
      ++ result "7" "false" "$DONE") = false := by kernel_rfl
theorem no_trailing :
    ok (add "'x','y','yield x+y;'" "9" ++ "var hidden") = false := by kernel_rfl

theorem initial_unchanged : checkRealm 2 (effectScript "calls+=4" "0") = false := by kernel_rfl
theorem unsupported_body : checkRealm 2 (effectScript "calls=4" "4") = false := by kernel_rfl
theorem no_other_count : checkRealm 1 (effectScript "calls+=4" "4") = false := by kernel_rfl
theorem no_skipping : checkRealm 1 (across "") = false := by kernel_rfl
theorem reject_object : checkRealm 1 (across (sample "{}")) = false := by kernel_rfl
theorem object_kept : Foreign.getProto (Foreign.pair (.object 7)) = some 7 := by kernel_rfl
theorem no_unread :
    checkRealm 1 (across (sample "null" ++ "fn()")) = false := by kernel_rfl


end JsProof.Test262.AsyncConstruct.Tests

#print axioms JsProof.Test262.AsyncConstruct.Tokens
#print axioms JsProof.Test262.AsyncConstruct.lexAll
#print axioms JsProof.Test262.AsyncConstruct.tokenize
#print axioms JsProof.Test262.AsyncConstruct.Feature
#print axioms JsProof.Test262.AsyncConstruct.Formals
#print axioms JsProof.Test262.AsyncConstruct.Body
#print axioms JsProof.Test262.AsyncConstruct.special
#print axioms JsProof.Test262.AsyncConstruct.formals
#print axioms JsProof.Test262.AsyncConstruct.body
#print axioms JsProof.Test262.AsyncConstruct.Product
#print axioms JsProof.Test262.AsyncConstruct.assemble
#print axioms JsProof.Test262.AsyncConstruct.partition
#print axioms JsProof.Test262.AsyncConstruct.compile
#print axioms JsProof.Test262.AsyncConstruct.separate
#print axioms JsProof.Test262.AsyncConstruct.error_iff
#print axioms JsProof.Test262.AsyncConstruct.early_error
#print axioms JsProof.Test262.AsyncConstruct.body_allowed
#print axioms JsProof.Test262.AsyncConstruct.Entry
#print axioms JsProof.Test262.AsyncConstruct.literal
#print axioms JsProof.Test262.AsyncConstruct.ctor
#print axioms JsProof.Test262.AsyncConstruct.allowed
#print axioms JsProof.Test262.AsyncConstruct.create
#print axioms JsProof.Test262.AsyncConstruct.constructor_found
#print axioms JsProof.Test262.AsyncConstruct.call_or_construct
#print axioms JsProof.Test262.AsyncConstruct.activate
#print axioms JsProof.Test262.AsyncConstruct.supported
#print axioms JsProof.Test262.AsyncConstruct.suspended
#print axioms JsProof.Test262.AsyncConstruct.First
#print axioms JsProof.Test262.AsyncConstruct.firstStep
#print axioms JsProof.Test262.AsyncConstruct.value
#print axioms JsProof.Test262.AsyncConstruct.sum
#print axioms JsProof.Test262.AsyncConstruct.errors
#print axioms JsProof.Test262.AsyncConstruct.throwsCorrect
#print axioms JsProof.Test262.AsyncConstruct.syntaxInstance
#print axioms JsProof.Test262.AsyncConstruct.distinct_errors
#print axioms JsProof.Test262.AsyncConstruct.Example
#print axioms JsProof.Test262.AsyncConstruct.attempt
#print axioms JsProof.Test262.AsyncConstruct.same_error
#print axioms JsProof.Test262.AsyncConstruct.Expect
#print axioms JsProof.Test262.AsyncConstruct.Expect.reply
#print axioms JsProof.Test262.AsyncConstruct.Call
#print axioms JsProof.Test262.AsyncConstruct.Program
#print axioms JsProof.Test262.AsyncConstruct.Task
#print axioms JsProof.Test262.AsyncConstruct.Actor
#print axioms JsProof.Test262.AsyncConstruct.Op
#print axioms JsProof.Test262.AsyncConstruct.Transition
#print axioms JsProof.Test262.AsyncConstruct.World
#print axioms JsProof.Test262.AsyncConstruct.checkResult
#print axioms JsProof.Test262.AsyncConstruct.begin
#print axioms JsProof.Test262.AsyncConstruct.start
#print axioms JsProof.Test262.AsyncConstruct.throws_before_jobs
#print axioms JsProof.Test262.AsyncConstruct.waiting
#print axioms JsProof.Test262.AsyncConstruct.yieldValue
#print axioms JsProof.Test262.AsyncConstruct.completes_in_order
#print axioms JsProof.Test262.AsyncConstruct.deliver
#print axioms JsProof.Test262.AsyncConstruct.notification
#print axioms JsProof.Test262.AsyncConstruct.compare
#print axioms JsProof.Test262.AsyncConstruct.rejectCheck
#print axioms JsProof.Test262.AsyncConstruct.dispatch
#print axioms JsProof.Test262.AsyncConstruct.next
#print axioms JsProof.Test262.AsyncConstruct.View
#print axioms JsProof.Test262.AsyncConstruct.view
#print axioms JsProof.Test262.AsyncConstruct.expected
#print axioms JsProof.Test262.AsyncConstruct.driver
#print axioms JsProof.Test262.AsyncConstruct.checked
#print axioms JsProof.Test262.AsyncConstruct.Passes
#print axioms JsProof.Test262.AsyncConstruct.Execution
#print axioms JsProof.Test262.AsyncConstruct.before_start
#print axioms JsProof.Test262.AsyncConstruct.recorded
#print axioms JsProof.Test262.AsyncConstruct.observed
#print axioms JsProof.Test262.AsyncConstruct.history
#print axioms JsProof.Test262.AsyncConstruct.budget
#print axioms JsProof.Test262.AsyncConstruct.finished
#print axioms JsProof.Test262.AsyncConstruct.check_iff
#print axioms JsProof.Test262.AsyncConstruct.literalHead
#print axioms JsProof.Test262.AsyncConstruct.declaration
#print axioms JsProof.Test262.AsyncConstruct.strings
#print axioms JsProof.Test262.AsyncConstruct.createCall
#print axioms JsProof.Test262.AsyncConstruct.arguments
#print axioms JsProof.Test262.AsyncConstruct.expect
#print axioms JsProof.Test262.AsyncConstruct.invoke
#print axioms JsProof.Test262.AsyncConstruct.errorBranch
#print axioms JsProof.Test262.AsyncConstruct.early
#print axioms JsProof.Test262.AsyncConstruct.parse
#print axioms JsProof.Test262.AsyncConstruct.Pass
#print axioms JsProof.Test262.AsyncConstruct.pass
#print axioms JsProof.Test262.AsyncConstruct.syntax_paths
#print axioms JsProof.Test262.AsyncConstruct.executed
#print axioms JsProof.Test262.AsyncConstruct.Pass.observed
#print axioms JsProof.Test262.AsyncConstruct.Pass.replay
#print axioms JsProof.Test262.AsyncConstruct.Foreign.bObject
#print axioms JsProof.Test262.AsyncConstruct.Foreign.bFunction
#print axioms JsProof.Test262.AsyncConstruct.Foreign.bBase
#print axioms JsProof.Test262.AsyncConstruct.Foreign.bCtor
#print axioms JsProof.Test262.AsyncConstruct.Foreign.bFunctionCtor
#print axioms JsProof.Test262.AsyncConstruct.Foreign.aObjectCtor
#print axioms JsProof.Test262.AsyncConstruct.Foreign.targetProto
#print axioms JsProof.Test262.AsyncConstruct.Foreign.target
#print axioms JsProof.Test262.AsyncConstruct.Foreign.globalA
#print axioms JsProof.Test262.AsyncConstruct.Foreign.targetObject
#print axioms JsProof.Test262.AsyncConstruct.Foreign.pair
#print axioms JsProof.Test262.AsyncConstruct.Foreign.fresh
#print axioms JsProof.Test262.AsyncConstruct.Foreign.put
#print axioms JsProof.Test262.AsyncConstruct.Foreign.target_write
#print axioms JsProof.Test262.AsyncConstruct.Foreign.getProto
#print axioms JsProof.Test262.AsyncConstruct.Foreign.from_realm
#print axioms JsProof.Test262.AsyncConstruct.Foreign.Work
#print axioms JsProof.Test262.AsyncConstruct.Foreign.Created
#print axioms JsProof.Test262.AsyncConstruct.Foreign.allocate
#print axioms JsProof.Test262.AsyncConstruct.Foreign.reflect
#print axioms JsProof.Test262.AsyncConstruct.Foreign.fresh_layout
#print axioms JsProof.Test262.AsyncConstruct.Foreign.Sample
#print axioms JsProof.Test262.AsyncConstruct.Foreign.Sample.eval
#print axioms JsProof.Test262.AsyncConstruct.Foreign.Snapshot
#print axioms JsProof.Test262.AsyncConstruct.Foreign.wanted
#print axioms JsProof.Test262.AsyncConstruct.Foreign.trial
#print axioms JsProof.Test262.AsyncConstruct.Foreign.first_trial
#print axioms JsProof.Test262.AsyncConstruct.Foreign.many
#print axioms JsProof.Test262.AsyncConstruct.Foreign.Runs
#print axioms JsProof.Test262.AsyncConstruct.Foreign.many_iff
#print axioms JsProof.Test262.AsyncConstruct.Foreign.all_checks
#print axioms JsProof.Test262.AsyncConstruct.Foreign.default_direct
#print axioms JsProof.Test262.AsyncConstruct.Foreign.Activation
#print axioms JsProof.Test262.AsyncConstruct.Foreign.call
#print axioms JsProof.Test262.AsyncConstruct.Foreign.local_chain
#print axioms JsProof.Test262.AsyncConstruct.Foreign.increment
#print axioms JsProof.Test262.AsyncConstruct.Foreign.Tasks
#print axioms JsProof.Test262.AsyncConstruct.Foreign.settled
#print axioms JsProof.Test262.AsyncConstruct.Foreign.pull
#print axioms JsProof.Test262.AsyncConstruct.Foreign.returned
#print axioms JsProof.Test262.AsyncConstruct.Foreign.Store
#print axioms JsProof.Test262.AsyncConstruct.Foreign.Ready
#print axioms JsProof.Test262.AsyncConstruct.Foreign.prepare
#print axioms JsProof.Test262.AsyncConstruct.Foreign.End
#print axioms JsProof.Test262.AsyncConstruct.Foreign.run
#print axioms JsProof.Test262.AsyncConstruct.Foreign.counter
#print axioms JsProof.Test262.AsyncConstruct.Foreign.observations
#print axioms JsProof.Test262.AsyncConstruct.Foreign.Exact
#print axioms JsProof.Test262.AsyncConstruct.Foreign.exact_iff
#print axioms JsProof.Test262.AsyncConstruct.Foreign.side_effect
#print axioms JsProof.Test262.AsyncConstruct.Foreign.Script
#print axioms JsProof.Test262.AsyncConstruct.Foreign.Script.realms
#print axioms JsProof.Test262.AsyncConstruct.Foreign.Script.Success
#print axioms JsProof.Test262.AsyncConstruct.Foreign.evaluate
#print axioms JsProof.Test262.AsyncConstruct.Foreign.evaluate_iff
#print axioms JsProof.Test262.AsyncConstruct.Foreign.realm
#print axioms JsProof.Test262.AsyncConstruct.Foreign.evalLiteral
#print axioms JsProof.Test262.AsyncConstruct.Foreign.ctorBinding
#print axioms JsProof.Test262.AsyncConstruct.Foreign.getProtoHead
#print axioms JsProof.Test262.AsyncConstruct.Foreign.targetBinding
#print axioms JsProof.Test262.AsyncConstruct.Foreign.beginConstruct
#print axioms JsProof.Test262.AsyncConstruct.Foreign.closeConstruct
#print axioms JsProof.Test262.AsyncConstruct.Foreign.observedBase
#print axioms JsProof.Test262.AsyncConstruct.Foreign.setPrototype
#print axioms JsProof.Test262.AsyncConstruct.Foreign.replacement
#print axioms JsProof.Test262.AsyncConstruct.Foreign.trials
#print axioms JsProof.Test262.AsyncConstruct.Foreign.repeated
#print axioms JsProof.Test262.AsyncConstruct.Foreign.effect
#print axioms JsProof.Test262.AsyncConstruct.Foreign.parseSource
#print axioms JsProof.Test262.AsyncConstruct.Foreign.constructor_properties
#print axioms JsProof.Test262.AsyncConstruct.Foreign.checkedFor
#print axioms JsProof.Test262.AsyncConstruct.Foreign.checked_iff
#print axioms JsProof.Test262.AsyncConstruct.Foreign.Pass
#print axioms JsProof.Test262.AsyncConstruct.Foreign.pass
#print axioms JsProof.Test262.AsyncConstruct.Foreign.Pass.replay
#print axioms JsProof.Test262.AsyncConstruct.Foreign.Pass.foreign
#print axioms JsProof.Test262.AsyncConstruct.Foreign.Pass.creator
#print axioms JsProof.Test262.AsyncConstruct.Tests.addition
#print axioms JsProof.Test262.AsyncConstruct.Tests.early_await
#print axioms JsProof.Test262.AsyncConstruct.Tests.creator
#print axioms JsProof.Test262.AsyncConstruct.Tests.primitive
#print axioms JsProof.Test262.AsyncConstruct.Tests.early_yield
#print axioms JsProof.Test262.AsyncConstruct.Tests.no_mixed
#print axioms JsProof.Test262.AsyncConstruct.Tests.no_unknown
#print axioms JsProof.Test262.AsyncConstruct.Tests.malformed
#print axioms JsProof.Test262.AsyncConstruct.Tests.wrong_add
#print axioms JsProof.Test262.AsyncConstruct.Tests.split
#print axioms JsProof.Test262.AsyncConstruct.Tests.split_comment
#print axioms JsProof.Test262.AsyncConstruct.Tests.unsupported_newline
#print axioms JsProof.Test262.AsyncConstruct.Tests.no_cast
#print axioms JsProof.Test262.AsyncConstruct.Tests.no_duplicate
#print axioms JsProof.Test262.AsyncConstruct.Tests.empty
#print axioms JsProof.Test262.AsyncConstruct.Tests.construct
#print axioms JsProof.Test262.AsyncConstruct.Tests.single
#print axioms JsProof.Test262.AsyncConstruct.Tests.no_second
#print axioms JsProof.Test262.AsyncConstruct.Tests.no_trailing
#print axioms JsProof.Test262.AsyncConstruct.Tests.initial_unchanged
#print axioms JsProof.Test262.AsyncConstruct.Tests.unsupported_body
#print axioms JsProof.Test262.AsyncConstruct.Tests.no_other_count
#print axioms JsProof.Test262.AsyncConstruct.Tests.no_skipping
#print axioms JsProof.Test262.AsyncConstruct.Tests.reject_object
#print axioms JsProof.Test262.AsyncConstruct.Tests.object_kept
#print axioms JsProof.Test262.AsyncConstruct.Tests.no_unread
