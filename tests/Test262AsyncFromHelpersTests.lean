import Test262AsyncFromHelpers
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.AsyncFromHelpers.Tests

private def read (s : String) : Option Program := do
  let .ok tokens := lexAll s | none
  parse tokens



private def accepts (s : String) := (read s).any Program.check

private def pre := "var returnCount=0;const obj={[Symbol.iterator](){return {" ++
  "next(){return {value:7,done:false}},"
private def producer := "return(){returnCount+=1;return 11}"
private def inner := "}}};async function* wrapper(){yield* obj}var iter=wrapper();"
private def front := "asyncTest(async()=>{await assert.throwsAsync("
private def tail := "async()=>{await iter.next();return iter.throw()});"
private def count := "assert.sameValue(returnCount,1);"
private def finalPull := "const result=await iter.next();assert(result.done);" ++
  "assert.sameValue(result.value,undefined)"
private def probe (op ctor expected last : String) :=
  pre ++ op ++ inner ++ front ++ ctor ++ "," ++ tail ++ expected ++ last ++ "})"
private def nested := probe producer "TypeError" count finalPull

private def before := "var returnArgumentsLength;var syncIterator={" ++
  "[Symbol.iterator](){return this},next(){return {value:8,done:false}}," ++
  "return(){returnArgumentsLength=arguments.length;return {done:true}}};"
private def loop := before ++ "asyncTest(async()=>{for await(const x of syncIterator){break}" ++
  "assert.sameValue(returnArgumentsLength,0)})"

private def rejected := "var finallyCount=0;function Reject(){}" ++
  "function* gen(){try{yield Promise.reject(new Reject())}finally{finallyCount+=1}}" ++
  "async function* asyncg(){yield* gen()}" ++ front ++ "Reject,async()=>asyncg().next());" ++
  "assert.sameValue(finallyCount,1)})"

example : accepts nested = true := by kernel_rfl
example : accepts loop = true := by kernel_rfl
example : accepts rejected = true := by kernel_rfl

private def pFront := "var finallyCount=0;function CatchError(){}var thrownError=new CatchError();" ++
  "function* gen(){try{const p=Promise.resolve('quiet');Object.defineProperty(p,'constructor',{" ++
  "get(){throw thrownError}});yield p}finally{finallyCount+=1}}" ++
  "async function* iter(){yield* gen()}"
private def poisonCase := pFront ++ "asyncTest(async function(){await assert.throwsAsync(" ++
  "CatchError,async()=>iter().next());assert.sameValue(finallyCount,1)})"
private def opening (s : String) : Option Nat := do
  let p ← read s
  p.measure (← p.start)

example : accepts poisonCase = true := by kernel_rfl
example : opening poisonCase = some 1 := by kernel_rfl

example : opening rejected = some 0 := by kernel_rfl
example : opening nested = some 0 := by kernel_rfl
example : opening loop = none := by kernel_rfl

private def within (s : String) (n : Nat) := (read s).any (fun p => p.checkWithin n)
example : within nested 13 = true := by kernel_rfl
example : within nested 12 = false := by kernel_rfl
example : within loop 5 = true := by kernel_rfl
example : within loop 4 = false := by kernel_rfl
example : within rejected 10 = true := by kernel_rfl
example : within rejected 9 = false := by kernel_rfl
example : within poisonCase 9 = true := by kernel_rfl
example : within poisonCase 8 = false := by kernel_rfl

private def trap (expect : String) := "var returnCount=0;var caught=false;" ++
  "const syncIterator={[Symbol.iterator](){return {next(){return {" ++
  "value:Promise.reject('miss'),done:false}},return(){returnCount+=1}}}};" ++
  "asyncTest(async()=>{try{for await(let x of syncIterator);}catch(e){" ++
  "caught=true;assert.sameValue(e,'" ++ expect ++ "')}" ++
  "assert.sameValue(returnCount,1);assert(caught)})"

example : accepts (trap "miss") = true := by kernel_rfl
example : accepts (trap "wrong") = false := by kernel_rfl
example : (read (nested ++ ";$DONE();")).isSome = false := by kernel_rfl
example : (read ("let C={};" ++ nested)).isSome = false := by kernel_rfl
example : (read (probe producer "TypeError" count "")).isSome = false := by kernel_rfl
example : (read (probe producer "CatchError" count finalPull)).isSome = false :=
  by kernel_rfl
example : (read (probe producer "TypeError" "assert.sameValue(returnCount,side());" finalPull)).isSome =
    false := by kernel_rfl
example : accepts (probe producer "TypeError" "assert.sameValue(returnCount,0);" finalPull) =
    false := by kernel_rfl
example : accepts (probe ("get return(){returnCount+=1;return undefined}") "TypeError"
    count finalPull) = true := by kernel_rfl
example : accepts (probe ("return(){returnCount+=1;return {done:true}}") "TypeError"
    count finalPull) = true := by kernel_rfl
example : (read (probe ("return(){returnCount+=1;return {value:Promise.reject('lost'),done:true}}")
    "TypeError" count finalPull)).isSome = false := by kernel_rfl
example : (read (probe ("return(){returnCount+=1;return/*\n*/1}") "TypeError"
    count finalPull)).isSome = false := by kernel_rfl

private def wrongCtor := pFront ++ "asyncTest(async function(){await assert.throwsAsync(" ++
  "TypeError,async()=>iter().next());assert.sameValue(finallyCount,1)})"
example : (read wrongCtor).isSome = true := by kernel_rfl
example : accepts wrongCtor = false := by kernel_rfl

example : AsyncFromSync.Request.value ⟨.next,none⟩ =
    AsyncFromSync.Request.value ⟨.next,some .undef⟩ := rfl
example : argumentsLength ⟨.next,none⟩ ≠ argumentsLength ⟨.next,some .undef⟩ := by decide


end JsProof.Test262.AsyncFromHelpers.Tests

#print axioms JsProof.Test262.AsyncFromHelpers.argumentsLength
#print axioms JsProof.Test262.AsyncFromHelpers.omitted
#print axioms JsProof.Test262.AsyncFromHelpers.Watch
#print axioms JsProof.Test262.AsyncFromHelpers.Watch.initial
#print axioms JsProof.Test262.AsyncFromHelpers.Watch.update
#print axioms JsProof.Test262.AsyncFromHelpers.Watch.read
#print axioms JsProof.Test262.AsyncFromHelpers.Watch.expected
#print axioms JsProof.Test262.AsyncFromHelpers.read_append
#print axioms JsProof.Test262.AsyncFromHelpers.callback_arity
#print axioms JsProof.Test262.AsyncFromHelpers.getter_increments
#print axioms JsProof.Test262.AsyncFromHelpers.close_called_once
#print axioms JsProof.Test262.AsyncFromHelpers.no_call_after_get_failure
#print axioms JsProof.Test262.AsyncFromHelpers.missing_throw
#print axioms JsProof.Test262.AsyncFromHelpers.wrapper_wait_preserves
#print axioms JsProof.Test262.AsyncFromHelpers.Constructor
#print axioms JsProof.Test262.AsyncFromHelpers.Loop
#print axioms JsProof.Test262.AsyncFromHelpers.Scenario
#print axioms JsProof.Test262.AsyncFromHelpers.Counter
#print axioms JsProof.Test262.AsyncFromHelpers.Comparison
#print axioms JsProof.Test262.AsyncFromHelpers.Program
#print axioms JsProof.Test262.AsyncFromHelpers.Program.constructor
#print axioms JsProof.Test262.AsyncFromHelpers.Probe
#print axioms JsProof.Test262.AsyncFromHelpers.Probe.ok
#print axioms JsProof.Test262.AsyncFromHelpers.Probe.Good
#print axioms JsProof.Test262.AsyncFromHelpers.Probe.ok_iff
#print axioms JsProof.Test262.AsyncFromHelpers.Comparison.goal
#print axioms JsProof.Test262.AsyncFromHelpers.Program.expected
#print axioms JsProof.Test262.AsyncFromHelpers.first
#print axioms JsProof.Test262.AsyncFromHelpers.exitLoop
#print axioms JsProof.Test262.AsyncFromHelpers.Program.requests
#print axioms JsProof.Test262.AsyncFromHelpers.pull
#print axioms JsProof.Test262.AsyncFromHelpers.Program.plan
#print axioms JsProof.Test262.AsyncFromHelpers.Reply
#print axioms JsProof.Test262.AsyncFromHelpers.completed
#print axioms JsProof.Test262.AsyncFromHelpers.replies
#print axioms JsProof.Test262.AsyncFromHelpers.omitted_next
#print axioms JsProof.Test262.AsyncFromHelpers.omitted_return
#print axioms JsProof.Test262.AsyncFromHelpers.Site
#print axioms JsProof.Test262.AsyncFromHelpers.Kind
#print axioms JsProof.Test262.AsyncFromHelpers.Kind.label
#print axioms JsProof.Test262.AsyncFromHelpers.Log
#print axioms JsProof.Test262.AsyncFromHelpers.World
#print axioms JsProof.Test262.AsyncFromHelpers.World.events
#print axioms JsProof.Test262.AsyncFromHelpers.Program.measure
#print axioms JsProof.Test262.AsyncFromHelpers.World.allocated
#print axioms JsProof.Test262.AsyncFromHelpers.observe
#print axioms JsProof.Test262.AsyncFromHelpers.checkAll
#print axioms JsProof.Test262.AsyncFromHelpers.succeed
#print axioms JsProof.Test262.AsyncFromHelpers.failure
#print axioms JsProof.Test262.AsyncFromHelpers.checks
#print axioms JsProof.Test262.AsyncFromHelpers.waiting
#print axioms JsProof.Test262.AsyncFromHelpers.link
#print axioms JsProof.Test262.AsyncFromHelpers.adopt
#print axioms JsProof.Test262.AsyncFromHelpers.forward
#print axioms JsProof.Test262.AsyncFromHelpers.installed
#print axioms JsProof.Test262.AsyncFromHelpers.finish
#print axioms JsProof.Test262.AsyncFromHelpers.terminal
#print axioms JsProof.Test262.AsyncFromHelpers.expectedCtor
#print axioms JsProof.Test262.AsyncFromHelpers.examine
#print axioms JsProof.Test262.AsyncFromHelpers.afterCheck
#print axioms JsProof.Test262.AsyncFromHelpers.raise
#print axioms JsProof.Test262.AsyncFromHelpers.completeLoop
#print axioms JsProof.Test262.AsyncFromHelpers.stepLoop
#print axioms JsProof.Test262.AsyncFromHelpers.closeLoop
#print axioms JsProof.Test262.AsyncFromHelpers.handle
#print axioms JsProof.Test262.AsyncFromHelpers.Program.machine
#print axioms JsProof.Test262.AsyncFromHelpers.throwsAsync
#print axioms JsProof.Test262.AsyncFromHelpers.main
#print axioms JsProof.Test262.AsyncFromHelpers.Program.start
#print axioms JsProof.Test262.AsyncFromHelpers.schedule
#print axioms JsProof.Test262.AsyncFromHelpers.caught
#print axioms JsProof.Test262.AsyncFromHelpers.iterations
#print axioms JsProof.Test262.AsyncFromHelpers.World.idle
#print axioms JsProof.Test262.AsyncFromHelpers.World.requests
#print axioms JsProof.Test262.AsyncFromHelpers.World.results
#print axioms JsProof.Test262.AsyncFromHelpers.delayed_adoption
#print axioms JsProof.Test262.AsyncFromHelpers.install_pending
#print axioms JsProof.Test262.AsyncFromHelpers.install_ready
#print axioms JsProof.Test262.AsyncFromHelpers.forward_pending
#print axioms JsProof.Test262.AsyncFromHelpers.done_once
#print axioms JsProof.Test262.AsyncFromHelpers.failed_notice
#print axioms JsProof.Test262.AsyncFromHelpers.traceOK
#print axioms JsProof.Test262.AsyncFromHelpers.Observed
#print axioms JsProof.Test262.AsyncFromHelpers.trace_iff
#print axioms JsProof.Test262.AsyncFromHelpers.Program.post
#print axioms JsProof.Test262.AsyncFromHelpers.Post
#print axioms JsProof.Test262.AsyncFromHelpers.idle_iff
#print axioms JsProof.Test262.AsyncFromHelpers.Program.post_iff
#print axioms JsProof.Test262.AsyncFromHelpers.Program.opening
#print axioms JsProof.Test262.AsyncFromHelpers.Program.checkWithin
#print axioms JsProof.Test262.AsyncFromHelpers.Program.check
#print axioms JsProof.Test262.AsyncFromHelpers.Program.Pass
#print axioms JsProof.Test262.AsyncFromHelpers.Program.check_iff
#print axioms JsProof.Test262.AsyncFromHelpers.Program.sound
#print axioms JsProof.Test262.AsyncFromHelpers.Program.unique
#print axioms JsProof.Test262.AsyncFromHelpers.Tokens
#print axioms JsProof.Test262.AsyncFromHelpers.ending
#print axioms JsProof.Test262.AsyncFromHelpers.lexAll
#print axioms JsProof.Test262.AsyncFromHelpers.units
#print axioms JsProof.Test262.AsyncFromHelpers.word
#print axioms JsProof.Test262.AsyncFromHelpers.Prelude
#print axioms JsProof.Test262.AsyncFromHelpers.zero
#print axioms JsProof.Test262.AsyncFromHelpers.one
#print axioms JsProof.Test262.AsyncFromHelpers.readCounter
#print axioms JsProof.Test262.AsyncFromHelpers.readConstructor
#print axioms JsProof.Test262.AsyncFromHelpers.readPrelude
#print axioms JsProof.Test262.AsyncFromHelpers.readRejection
#print axioms JsProof.Test262.AsyncFromHelpers.poison
#print axioms JsProof.Test262.AsyncFromHelpers.readValue
#print axioms JsProof.Test262.AsyncFromHelpers.normalRecord
#print axioms JsProof.Test262.AsyncFromHelpers.recordBody
#print axioms JsProof.Test262.AsyncFromHelpers.arity
#print axioms JsProof.Test262.AsyncFromHelpers.Source
#print axioms JsProof.Test262.AsyncFromHelpers.generator
#print axioms JsProof.Test262.AsyncFromHelpers.cleanupMethod
#print axioms JsProof.Test262.AsyncFromHelpers.getter
#print axioms JsProof.Test262.AsyncFromHelpers.counted
#print axioms JsProof.Test262.AsyncFromHelpers.methods
#print axioms JsProof.Test262.AsyncFromHelpers.readObject
#print axioms JsProof.Test262.AsyncFromHelpers.producer
#print axioms JsProof.Test262.AsyncFromHelpers.useSource
#print axioms JsProof.Test262.AsyncFromHelpers.arrow
#print axioms JsProof.Test262.AsyncFromHelpers.beginClient
#print axioms JsProof.Test262.AsyncFromHelpers.endClient
#print axioms JsProof.Test262.AsyncFromHelpers.comparison
#print axioms JsProof.Test262.AsyncFromHelpers.comparisons
#print axioms JsProof.Test262.AsyncFromHelpers.iteration
#print axioms JsProof.Test262.AsyncFromHelpers.readLoop
#print axioms JsProof.Test262.AsyncFromHelpers.loopClient
#print axioms JsProof.Test262.AsyncFromHelpers.delegate
#print axioms JsProof.Test262.AsyncFromHelpers.instanceName
#print axioms JsProof.Test262.AsyncFromHelpers.plainError
#print axioms JsProof.Test262.AsyncFromHelpers.argument
#print axioms JsProof.Test262.AsyncFromHelpers.expected
#print axioms JsProof.Test262.AsyncFromHelpers.subject
#print axioms JsProof.Test262.AsyncFromHelpers.terminalChecks
#print axioms JsProof.Test262.AsyncFromHelpers.delegatedClient
#print axioms JsProof.Test262.AsyncFromHelpers.parse
#print axioms JsProof.Test262.AsyncFromHelpers.Pass
#print axioms JsProof.Test262.AsyncFromHelpers.pass
#print axioms JsProof.Test262.AsyncFromHelpers.Pass.observed
#print axioms JsProof.Test262.AsyncFromHelpers.Post.resumed
#print axioms JsProof.Test262.AsyncFromHelpers.Post.break_once
#print axioms JsProof.Test262.AsyncFromHelpers.Post.throw_getter
