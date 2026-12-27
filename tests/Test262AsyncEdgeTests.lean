import Test262Reflexivity
import Test262AsyncLet
import Test262AsyncHead
import Test262AsyncNull
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.AsyncEdge.Tests


private def letRead (strict : Bool) (text : String) : Option AsyncLet.Program := do
  let .ok ts := AsyncLet.lexAll text | none
  AsyncLet.parse strict ts

private def headRead (text : String) : Option AsyncHead.Program := do
  let .ok ts := AsyncHead.lexAll text | none
  AsyncHead.parse ts

private def nullRead (text : String) : Option AsyncNull.Program := do
  let .ok ts := AsyncNull.lexAll text | none
  AsyncNull.parse ts

private def let_comment_block_src := "async function* f(){for await(var x of []) let/*\n*/{}}"
theorem let_comment_block_case : (letRead false let_comment_block_src).map AsyncLet.Program.check = some true := by kernel_rfl
theorem let_comment_block_strict : letRead true let_comment_block_src = none := by kernel_rfl

private def let_assigned_src := "async function* f(){for await(var x of []) let\nx=0;}"
theorem let_assigned_case : (letRead false let_assigned_src).map AsyncLet.Program.check = some true := by kernel_rfl
theorem let_assigned_strict : letRead true let_assigned_src = none := by kernel_rfl

private def let_same_block_src := "async function* f(){for await(var x of []) let {}}"
theorem let_same_block_case : (letRead false let_same_block_src).map AsyncLet.Program.check = none := by kernel_rfl

private def let_same_identifier_src := "async function* f(){for await(var x of []) let x=0;}"
theorem let_same_identifier_case : (letRead false let_same_identifier_src).map AsyncLet.Program.check = none := by kernel_rfl

private def let_async_newline_src := "async\nfunction* f(){for await(var x of []) let\n{}}"
theorem let_async_newline_case : (letRead false let_async_newline_src).map AsyncLet.Program.check = none := by kernel_rfl

private def let_invocation_src := "async function* f(){for await(var x of []) let\n{}} f().next();"
theorem let_invocation_case : (letRead false let_invocation_src).map AsyncLet.Program.check = none := by kernel_rfl

private def let_strict_directive_src := "\"use strict\";async function* f(){for await(var x of []) let\n{}}"
theorem let_strict_directive_case : (letRead false let_strict_directive_src).map AsyncLet.Program.check = none := by kernel_rfl

private def head_empty_src := "let async; async function fn(){for await(async of []);} fn().then(()=>assert.sameValue(async,undefined),$DONE).then($DONE,$DONE);"
theorem head_empty_case : (headRead head_empty_src).map AsyncHead.Program.check = some true := by kernel_rfl

private def head_zero_src := "let async; async function fn(){for await(async of [0]);} fn().then(()=>assert.sameValue(async,0),$DONE).then($DONE,$DONE);"
theorem head_zero_case : (headRead head_zero_src).map AsyncHead.Program.check = some true := by kernel_rfl

private def head_repeated_src := "let async; async function fn(){for await(async of [2,2,3,3,4]);} fn().then(()=>assert.sameValue(async,4),$DONE).then($DONE,$DONE);"
theorem head_repeated_case : (headRead head_repeated_src).map AsyncHead.Program.check = some true := by kernel_rfl

private def head_boundary_src := "let async; async function fn(){for await(async of [0,9007199254740991,]);} fn().then(()=>assert.sameValue(async,9007199254740991),$DONE).then($DONE,$DONE);"
theorem head_boundary_case : (headRead head_boundary_src).map AsyncHead.Program.check = some true := by kernel_rfl

private def head_wrong_last_src := "let async; async function fn(){for await(async of [32,11,10]);} fn().then(()=>assert.sameValue(async,11),$DONE).then($DONE,$DONE);"
theorem head_wrong_last_case : (headRead head_wrong_last_src).map AsyncHead.Program.check = some false := by kernel_rfl
private def head_wrong_last : AsyncHead.Program := (headRead head_wrong_last_src).getD ⟨[],none⟩
private def head_wrong_last_state : AsyncHead.World := (head_wrong_last.driver.run head_wrong_last.budget).getD ⟨⟨.checking,[],[],none⟩,{}⟩
theorem head_wrong_last_read : headRead head_wrong_last_src = some head_wrong_last := by kernel_rfl
theorem head_wrong_last_refuted : ¬ head_wrong_last.driver.Passes := by
  have done : head_wrong_last.driver.run head_wrong_last.budget = some head_wrong_last_state := by kernel_rfl
  have bad : decide (head_wrong_last.driver.valid head_wrong_last_state) = false := by kernel_rfl
  exact Driver.refute done (of_decide_eq_false bad)

private def head_wrong_empty_src := "let async; async function fn(){for await(async of []);} fn().then(()=>assert.sameValue(async,0),$DONE).then($DONE,$DONE);"
theorem head_wrong_empty_case : (headRead head_wrong_empty_src).map AsyncHead.Program.check = some false := by kernel_rfl
private def head_wrong_empty : AsyncHead.Program := (headRead head_wrong_empty_src).getD ⟨[],none⟩
private def head_wrong_empty_state : AsyncHead.World := (head_wrong_empty.driver.run head_wrong_empty.budget).getD ⟨⟨.checking,[],[],none⟩,{}⟩
theorem head_wrong_empty_read : headRead head_wrong_empty_src = some head_wrong_empty := by kernel_rfl
theorem head_wrong_empty_refuted : ¬ head_wrong_empty.driver.Passes := by
  have done : head_wrong_empty.driver.run head_wrong_empty.budget = some head_wrong_empty_state := by kernel_rfl
  have bad : decide (head_wrong_empty.driver.valid head_wrong_empty_state) = false := by kernel_rfl
  exact Driver.refute done (of_decide_eq_false bad)

private def head_unsafe_src := "let async; async function fn(){for await(async of [9007199254740992]);} fn().then(()=>assert.sameValue(async,9007199254740992),$DONE).then($DONE,$DONE);"
theorem head_unsafe_case : (headRead head_unsafe_src).map AsyncHead.Program.check = none := by kernel_rfl

private def head_hole_src := "let async; async function fn(){for await(async of [1,,2]);} fn().then(()=>assert.sameValue(async,2),$DONE).then($DONE,$DONE);"
theorem head_hole_case : (headRead head_hole_src).map AsyncHead.Program.check = none := by kernel_rfl

private def head_sync_loop_src := "let async; async function fn(){for(async of [7]);} fn().then(()=>assert.sameValue(async,7),$DONE).then($DONE,$DONE);"
theorem head_sync_loop_case : (headRead head_sync_loop_src).map AsyncHead.Program.check = none := by kernel_rfl

private def head_no_arrow_src := "let async; async function fn(){for await(async of [7]);} fn().then(()\n=>assert.sameValue(async,7),$DONE).then($DONE,$DONE);"
theorem head_no_arrow_case : (headRead head_no_arrow_src).map AsyncHead.Program.check = none := by kernel_rfl

private def head_shadow_src := "let async; async function fn(){for await(let async of [7]);} fn().then(()=>assert.sameValue(async,7),$DONE).then($DONE,$DONE);"
theorem head_shadow_case : (headRead head_shadow_src).map AsyncHead.Program.check = none := by kernel_rfl

private def head_double_src := "let async; async function fn(){for await(async of [7]);} fn().then(()=>assert.sameValue(async,7),$DONE).then($DONE,$DONE);$DONE();"
theorem head_double_case : (headRead head_double_src).map AsyncHead.Program.check = none := by kernel_rfl

private def null_undef_src := "var iterationCount=0; var returnGets=0; var iterable={}; iterable[Symbol.asyncIterator]=function(){return {next:function(){return {value:1,done:false};},get return(){returnGets+=1; return undefined;},};}; asyncTest(async function(){for await(var _ of iterable){iterationCount+=1;break;} assert.sameValue(iterationCount,1); assert.sameValue(returnGets,1);});"
theorem null_undef_case : (nullRead null_undef_src).map AsyncNull.Program.check = some true := by kernel_rfl

private def null_boundary_src := "var iterationCount=0; var returnGets=0; var iterable={}; iterable[Symbol.asyncIterator]=function(){return {next:function(){return {value:9007199254740991,done:false};},get return(){returnGets+=1; return null;},};}; asyncTest(async function(){for await(var _ of iterable){iterationCount+=1;break;} assert.sameValue(iterationCount,1); assert.sameValue(returnGets,1);});"
theorem null_boundary_case : (nullRead null_boundary_src).map AsyncNull.Program.check = some true := by kernel_rfl

private def null_raises_src := "var iterationCount=0; var returnGets=0; var iterable={}; iterable[Symbol.asyncIterator]=function(){return {next:function(){return {value:1,done:false};},get return(){returnGets+=1; throw new Test262Error();},};}; asyncTest(async function(){for await(var _ of iterable){iterationCount+=1;break;} assert.sameValue(iterationCount,1); assert.sameValue(returnGets,1);});"
theorem null_raises_case : (nullRead null_raises_src).map AsyncNull.Program.check = some false := by kernel_rfl
private def null_raises : AsyncNull.Program := (nullRead null_raises_src).getD ⟨0,.null,0,0⟩
private def null_raises_state : AsyncNull.World := (null_raises.driver.run 2).getD ⟨.pulling (AsyncNull.initial null_raises {}),{}⟩
theorem null_raises_read : nullRead null_raises_src = some null_raises := by kernel_rfl
theorem null_raises_refuted : ¬ null_raises.driver.Passes := by
  have done : null_raises.driver.run 2 = some null_raises_state := by kernel_rfl
  have bad : decide (null_raises.driver.valid null_raises_state) = false := by kernel_rfl
  exact Driver.refute done (of_decide_eq_false bad)

private def null_non_callable_src := "var iterationCount=0; var returnGets=0; var iterable={}; iterable[Symbol.asyncIterator]=function(){return {next:function(){return {value:1,done:false};},get return(){returnGets+=1; return true;},};}; asyncTest(async function(){for await(var _ of iterable){iterationCount+=1;break;} assert.sameValue(iterationCount,1); assert.sameValue(returnGets,1);});"
theorem null_non_callable_case : (nullRead null_non_callable_src).map AsyncNull.Program.check = some false := by kernel_rfl
private def null_non_callable : AsyncNull.Program := (nullRead null_non_callable_src).getD ⟨0,.null,0,0⟩
private def null_non_callable_state : AsyncNull.World := (null_non_callable.driver.run 2).getD ⟨.pulling (AsyncNull.initial null_non_callable {}),{}⟩
theorem null_non_callable_read : nullRead null_non_callable_src = some null_non_callable := by kernel_rfl
theorem null_non_callable_refuted : ¬ null_non_callable.driver.Passes := by
  have done : null_non_callable.driver.run 2 = some null_non_callable_state := by kernel_rfl
  have bad : decide (null_non_callable.driver.valid null_non_callable_state) = false := by kernel_rfl
  exact Driver.refute done (of_decide_eq_false bad)

private def null_wrong_iteration_src := "var iterationCount=0; var returnGets=0; var iterable={}; iterable[Symbol.asyncIterator]=function(){return {next:function(){return {value:1,done:false};},get return(){returnGets+=1; return null;},};}; asyncTest(async function(){for await(var _ of iterable){iterationCount+=1;break;} assert.sameValue(iterationCount,2); assert.sameValue(returnGets,1);});"
theorem null_wrong_iteration_case : (nullRead null_wrong_iteration_src).map AsyncNull.Program.check = some false := by kernel_rfl
private def null_wrong_iteration : AsyncNull.Program := (nullRead null_wrong_iteration_src).getD ⟨0,.null,0,0⟩
private def null_wrong_iteration_state : AsyncNull.World := (null_wrong_iteration.driver.run 2).getD ⟨.pulling (AsyncNull.initial null_wrong_iteration {}),{}⟩
theorem null_wrong_iteration_read : nullRead null_wrong_iteration_src = some null_wrong_iteration := by kernel_rfl
theorem null_wrong_iteration_refuted : ¬ null_wrong_iteration.driver.Passes := by
  have done : null_wrong_iteration.driver.run 2 = some null_wrong_iteration_state := by kernel_rfl
  have bad : decide (null_wrong_iteration.driver.valid null_wrong_iteration_state) = false := by kernel_rfl
  exact Driver.refute done (of_decide_eq_false bad)

private def null_wrong_gets_src := "var iterationCount=0; var returnGets=0; var iterable={}; iterable[Symbol.asyncIterator]=function(){return {next:function(){return {value:1,done:false};},get return(){returnGets+=1; return null;},};}; asyncTest(async function(){for await(var _ of iterable){iterationCount+=1;break;} assert.sameValue(iterationCount,1); assert.sameValue(returnGets,2);});"
theorem null_wrong_gets_case : (nullRead null_wrong_gets_src).map AsyncNull.Program.check = some false := by kernel_rfl
private def null_wrong_gets : AsyncNull.Program := (nullRead null_wrong_gets_src).getD ⟨0,.null,0,0⟩
private def null_wrong_gets_state : AsyncNull.World := (null_wrong_gets.driver.run 2).getD ⟨.pulling (AsyncNull.initial null_wrong_gets {}),{}⟩
theorem null_wrong_gets_read : nullRead null_wrong_gets_src = some null_wrong_gets := by kernel_rfl
theorem null_wrong_gets_refuted : ¬ null_wrong_gets.driver.Passes := by
  have done : null_wrong_gets.driver.run 2 = some null_wrong_gets_state := by kernel_rfl
  have bad : decide (null_wrong_gets.driver.valid null_wrong_gets_state) = false := by kernel_rfl
  exact Driver.refute done (of_decide_eq_false bad)

private def null_getter_line_src := "var iterationCount=0; var returnGets=0; var iterable={}; iterable[Symbol.asyncIterator]=function(){return {next:function(){return {value:1,done:false};},get return(){returnGets+=1; return\nnull;},};}; asyncTest(async function(){for await(var _ of iterable){iterationCount+=1;break;} assert.sameValue(iterationCount,1); assert.sameValue(returnGets,1);});"
theorem null_getter_line_case : (nullRead null_getter_line_src).map AsyncNull.Program.check = none := by kernel_rfl

private def null_throw_line_src := "var iterationCount=0; var returnGets=0; var iterable={}; iterable[Symbol.asyncIterator]=function(){return {next:function(){return {value:1,done:false};},get return(){returnGets+=1; throw\nnew Test262Error();},};}; asyncTest(async function(){for await(var _ of iterable){iterationCount+=1;break;} assert.sameValue(iterationCount,1); assert.sameValue(returnGets,1);});"
theorem null_throw_line_case : (nullRead null_throw_line_src).map AsyncNull.Program.check = none := by kernel_rfl

private def null_next_line_src := "var iterationCount=0; var returnGets=0; var iterable={}; iterable[Symbol.asyncIterator]=function(){return {next:function(){return\n{value:1,done:false};},get return(){returnGets+=1; return null;},};}; asyncTest(async function(){for await(var _ of iterable){iterationCount+=1;break;} assert.sameValue(iterationCount,1); assert.sameValue(returnGets,1);});"
theorem null_next_line_case : (nullRead null_next_line_src).map AsyncNull.Program.check = none := by kernel_rfl

private def null_skip_break_src := "var iterationCount=0; var returnGets=0; var iterable={}; iterable[Symbol.asyncIterator]=function(){return {next:function(){return {value:1,done:false};},get return(){returnGets+=1; return null;},};}; asyncTest(async function(){for await(var _ of iterable){iterationCount+=1;continue;} assert.sameValue(iterationCount,1); assert.sameValue(returnGets,1);});"
theorem null_skip_break_case : (nullRead null_skip_break_src).map AsyncNull.Program.check = none := by kernel_rfl

private def null_misbound_src := "var iterationCount=0; var returnGets=0; var iterable={}; iterable[Symbol.asyncIterator]=function(){return {next:function(){return {value:1,done:false};},get next(){returnGets+=1; return null;},};}; asyncTest(async function(){for await(var _ of iterable){iterationCount+=1;break;} assert.sameValue(iterationCount,1); assert.sameValue(returnGets,1);});"
theorem null_misbound_case : (nullRead null_misbound_src).map AsyncNull.Program.check = none := by kernel_rfl

private def null_non_async_src := "var iterationCount=0; var returnGets=0; var iterable={}; iterable[Symbol.asyncIterator]=function(){return {next:function(){return {value:1,done:false};},get return(){returnGets+=1; return null;},};}; asyncTest( function(){for await(var _ of iterable){iterationCount+=1;break;} assert.sameValue(iterationCount,1); assert.sameValue(returnGets,1);});"
theorem null_non_async_case : (nullRead null_non_async_src).map AsyncNull.Program.check = none := by kernel_rfl

private def null_extra_done_src := "var iterationCount=0; var returnGets=0; var iterable={}; iterable[Symbol.asyncIterator]=function(){return {next:function(){return {value:1,done:false};},get return(){returnGets+=1; return null;},};}; asyncTest(async function(){for await(var _ of iterable){iterationCount+=1;break;} assert.sameValue(iterationCount,1); assert.sameValue(returnGets,1);});$DONE();"
theorem null_extra_done_case : (nullRead null_extra_done_src).map AsyncNull.Program.check = none := by kernel_rfl

end JsProof.Test262.AsyncEdge.Tests

#print axioms JsProof.Test262.AsyncLet.Tokens
#print axioms JsProof.Test262.AsyncLet.lexAll
#print axioms JsProof.Test262.AsyncLet.Tail
#print axioms JsProof.Test262.AsyncLet.Program
#print axioms JsProof.Test262.AsyncLet.head
#print axioms JsProof.Test262.AsyncLet.following
#print axioms JsProof.Test262.AsyncLet.parse
#print axioms JsProof.Test262.AsyncLet.Boundary
#print axioms JsProof.Test262.AsyncLet.Boundary.newline
#print axioms JsProof.Test262.AsyncLet.following_iff
#print axioms JsProof.Test262.AsyncLet.parse_iff
#print axioms JsProof.Test262.AsyncLet.Statement
#print axioms JsProof.Test262.AsyncLet.Tail.statement
#print axioms JsProof.Test262.AsyncLet.Program.body
#print axioms JsProof.Test262.AsyncLet.RealmState
#print axioms JsProof.Test262.AsyncLet.instantiate
#print axioms JsProof.Test262.AsyncLet.instantiate_effects
#print axioms JsProof.Test262.AsyncLet.Dormant
#print axioms JsProof.Test262.AsyncLet.Program.check
#print axioms JsProof.Test262.AsyncLet.Pass
#print axioms JsProof.Test262.AsyncLet.pass
#print axioms JsProof.Test262.AsyncLet.never_strict
#print axioms JsProof.Test262.AsyncLet.Pass.effects
#print axioms JsProof.Test262.AsyncEdge.Op
#print axioms JsProof.Test262.AsyncEdge.World
#print axioms JsProof.Test262.AsyncEdge.Transition
#print axioms JsProof.Test262.AsyncEdge.Driver
#print axioms JsProof.Test262.AsyncEdge.bind_some
#print axioms JsProof.Test262.AsyncEdge.guard_true
#print axioms JsProof.Test262.AsyncEdge.Op.apply
#print axioms JsProof.Test262.AsyncEdge.issue
#print axioms JsProof.Test262.AsyncEdge.issued
#print axioms JsProof.Test262.AsyncEdge.send
#print axioms JsProof.Test262.AsyncEdge.sent
#print axioms JsProof.Test262.AsyncEdge.pop
#print axioms JsProof.Test262.AsyncEdge.Driver.engine
#print axioms JsProof.Test262.AsyncEdge.Driver.launch
#print axioms JsProof.Test262.AsyncEdge.Driver.run
#print axioms JsProof.Test262.AsyncEdge.Driver.valid
#print axioms JsProof.Test262.AsyncEdge.Driver.check
#print axioms JsProof.Test262.AsyncEdge.Execution
#print axioms JsProof.Test262.AsyncEdge.Driver.Passes
#print axioms JsProof.Test262.AsyncEdge.Driver.sound
#print axioms JsProof.Test262.AsyncEdge.Driver.checked
#print axioms JsProof.Test262.AsyncEdge.Driver.refute
#print axioms JsProof.Test262.AsyncEdge.Execution.deterministic
#print axioms JsProof.Test262.AsyncEdge.Execution.replay
#print axioms JsProof.Test262.AsyncEdge.Execution.queue
#print axioms JsProof.Test262.AsyncEdge.Execution.post
#print axioms JsProof.Test262.AsyncEdge.value
#print axioms JsProof.Test262.AsyncEdge.Safe
#print axioms JsProof.Test262.AsyncEdge.same_iff
#print axioms JsProof.Test262.AsyncHead.Tokens
#print axioms JsProof.Test262.AsyncHead.lexAll
#print axioms JsProof.Test262.AsyncHead.Program
#print axioms JsProof.Test262.AsyncHead.Program.SafeInput
#print axioms JsProof.Test262.AsyncHead.items
#print axioms JsProof.Test262.AsyncHead.expectation
#print axioms JsProof.Test262.AsyncHead.read
#print axioms JsProof.Test262.AsyncHead.parse
#print axioms JsProof.Test262.AsyncHead.parse_safe
#print axioms JsProof.Test262.AsyncHead.Tag
#print axioms JsProof.Test262.AsyncHead.Job
#print axioms JsProof.Test262.AsyncHead.Phase
#print axioms JsProof.Test262.AsyncHead.Cursor
#print axioms JsProof.Test262.AsyncHead.World
#print axioms JsProof.Test262.AsyncHead.Action
#print axioms JsProof.Test262.AsyncHead.pull
#print axioms JsProof.Test262.AsyncHead.launch
#print axioms JsProof.Test262.AsyncHead.ready
#print axioms JsProof.Test262.AsyncHead.unwrap
#print axioms JsProof.Test262.AsyncHead.resume
#print axioms JsProof.Test262.AsyncHead.assertion
#print axioms JsProof.Test262.AsyncHead.inspect
#print axioms JsProof.Test262.AsyncHead.payload
#print axioms JsProof.Test262.AsyncHead.notify
#print axioms JsProof.Test262.AsyncHead.dispatch
#print axioms JsProof.Test262.AsyncHead.Program.driver
#print axioms JsProof.Test262.AsyncHead.Program.budget
#print axioms JsProof.Test262.AsyncHead.Program.check
#print axioms JsProof.Test262.AsyncHead.Event
#print axioms JsProof.Test262.AsyncHead.mark
#print axioms JsProof.Test262.AsyncHead.pair
#print axioms JsProof.Test262.AsyncHead.path
#print axioms JsProof.Test262.AsyncHead.Ended
#print axioms JsProof.Test262.AsyncHead.Invariant
#print axioms JsProof.Test262.AsyncHead.Step
#print axioms JsProof.Test262.AsyncHead.started
#print axioms JsProof.Test262.AsyncHead.unwrapped
#print axioms JsProof.Test262.AsyncHead.last_written
#print axioms JsProof.Test262.AsyncHead.resumed
#print axioms JsProof.Test262.AsyncHead.inspected
#print axioms JsProof.Test262.AsyncHead.notified
#print axioms JsProof.Test262.AsyncHead.advanced
#print axioms JsProof.Test262.AsyncHead.schedule
#print axioms JsProof.Test262.AsyncHead.count
#print axioms JsProof.Test262.AsyncHead.Post
#print axioms JsProof.Test262.AsyncHead.effects
#print axioms JsProof.Test262.AsyncHead.Pass
#print axioms JsProof.Test262.AsyncHead.pass
#print axioms JsProof.Test262.AsyncHead.Pass.effects
#print axioms JsProof.Test262.AsyncNull.Tokens
#print axioms JsProof.Test262.AsyncNull.lexAll
#print axioms JsProof.Test262.AsyncNull.Getter
#print axioms JsProof.Test262.AsyncNull.Program
#print axioms JsProof.Test262.AsyncNull.Program.SafeInput
#print axioms JsProof.Test262.AsyncNull.nextMethod
#print axioms JsProof.Test262.AsyncNull.completion
#print axioms JsProof.Test262.AsyncNull.getter
#print axioms JsProof.Test262.AsyncNull.checkCounter
#print axioms JsProof.Test262.AsyncNull.read
#print axioms JsProof.Test262.AsyncNull.parse
#print axioms JsProof.Test262.AsyncNull.parse_safe
#print axioms JsProof.Test262.AsyncNull.Getter.result
#print axioms JsProof.Test262.AsyncNull.Getter.exit
#print axioms JsProof.Test262.AsyncNull.initial
#print axioms JsProof.Test262.AsyncNull.call
#print axioms JsProof.Test262.AsyncNull.get
#print axioms JsProof.Test262.AsyncNull.beginNext
#print axioms JsProof.Test262.AsyncNull.afterNext
#print axioms JsProof.Test262.AsyncNull.opened
#print axioms JsProof.Test262.AsyncNull.closed
#print axioms JsProof.Test262.AsyncNull.reached_next
#print axioms JsProof.Test262.AsyncNull.read_return
#print axioms JsProof.Test262.AsyncNull.null_preserves
#print axioms JsProof.Test262.AsyncNull.reached_break
#print axioms JsProof.Test262.AsyncNull.access_order
#print axioms JsProof.Test262.AsyncNull.Counter
#print axioms JsProof.Test262.AsyncNull.Check
#print axioms JsProof.Test262.AsyncNull.Check.holds
#print axioms JsProof.Test262.AsyncNull.Report
#print axioms JsProof.Test262.AsyncNull.failed
#print axioms JsProof.Test262.AsyncNull.compare
#print axioms JsProof.Test262.AsyncNull.observe
#print axioms JsProof.Test262.AsyncNull.report
#print axioms JsProof.Test262.AsyncNull.forward
#print axioms JsProof.Test262.AsyncNull.observation
#print axioms JsProof.Test262.AsyncNull.check_one
#print axioms JsProof.Test262.AsyncNull.successful
#print axioms JsProof.Test262.AsyncNull.compared
#print axioms JsProof.Test262.AsyncNull.comparison
#print axioms JsProof.Test262.AsyncNull.non_callable
#print axioms JsProof.Test262.AsyncNull.abrupt
#print axioms JsProof.Test262.AsyncNull.Tag
#print axioms JsProof.Test262.AsyncNull.Job
#print axioms JsProof.Test262.AsyncNull.Snapshot
#print axioms JsProof.Test262.AsyncNull.Phase
#print axioms JsProof.Test262.AsyncNull.World
#print axioms JsProof.Test262.AsyncNull.Action
#print axioms JsProof.Test262.AsyncNull.ready
#print axioms JsProof.Test262.AsyncNull.launch
#print axioms JsProof.Test262.AsyncNull.resume
#print axioms JsProof.Test262.AsyncNull.helper
#print axioms JsProof.Test262.AsyncNull.dispatch
#print axioms JsProof.Test262.AsyncNull.accepted
#print axioms JsProof.Test262.AsyncNull.Program.driver
#print axioms JsProof.Test262.AsyncNull.Program.check
#print axioms JsProof.Test262.AsyncNull.summary
#print axioms JsProof.Test262.AsyncNull.Invariant
#print axioms JsProof.Test262.AsyncNull.path
#print axioms JsProof.Test262.AsyncNull.started
#print axioms JsProof.Test262.AsyncNull.resumed
#print axioms JsProof.Test262.AsyncNull.advanced
#print axioms JsProof.Test262.AsyncNull.Post
#print axioms JsProof.Test262.AsyncNull.observed
#print axioms JsProof.Test262.AsyncNull.keep_jobs
#print axioms JsProof.Test262.AsyncNull.effects
#print axioms JsProof.Test262.AsyncNull.Pass
#print axioms JsProof.Test262.AsyncNull.pass
#print axioms JsProof.Test262.AsyncNull.Pass.effects
#print axioms JsProof.Test262.AsyncEdge.Tests.let_comment_block_case
#print axioms JsProof.Test262.AsyncEdge.Tests.let_comment_block_strict
#print axioms JsProof.Test262.AsyncEdge.Tests.let_assigned_case
#print axioms JsProof.Test262.AsyncEdge.Tests.let_assigned_strict
#print axioms JsProof.Test262.AsyncEdge.Tests.let_same_block_case
#print axioms JsProof.Test262.AsyncEdge.Tests.let_same_identifier_case
#print axioms JsProof.Test262.AsyncEdge.Tests.let_async_newline_case
#print axioms JsProof.Test262.AsyncEdge.Tests.let_invocation_case
#print axioms JsProof.Test262.AsyncEdge.Tests.let_strict_directive_case
#print axioms JsProof.Test262.AsyncEdge.Tests.head_empty_case
#print axioms JsProof.Test262.AsyncEdge.Tests.head_zero_case
#print axioms JsProof.Test262.AsyncEdge.Tests.head_repeated_case
#print axioms JsProof.Test262.AsyncEdge.Tests.head_boundary_case
#print axioms JsProof.Test262.AsyncEdge.Tests.head_wrong_last_case
#print axioms JsProof.Test262.AsyncEdge.Tests.head_wrong_last_read
#print axioms JsProof.Test262.AsyncEdge.Tests.head_wrong_last_refuted
#print axioms JsProof.Test262.AsyncEdge.Tests.head_wrong_empty_case
#print axioms JsProof.Test262.AsyncEdge.Tests.head_wrong_empty_read
#print axioms JsProof.Test262.AsyncEdge.Tests.head_wrong_empty_refuted
#print axioms JsProof.Test262.AsyncEdge.Tests.head_unsafe_case
#print axioms JsProof.Test262.AsyncEdge.Tests.head_hole_case
#print axioms JsProof.Test262.AsyncEdge.Tests.head_sync_loop_case
#print axioms JsProof.Test262.AsyncEdge.Tests.head_no_arrow_case
#print axioms JsProof.Test262.AsyncEdge.Tests.head_shadow_case
#print axioms JsProof.Test262.AsyncEdge.Tests.head_double_case
#print axioms JsProof.Test262.AsyncEdge.Tests.null_undef_case
#print axioms JsProof.Test262.AsyncEdge.Tests.null_boundary_case
#print axioms JsProof.Test262.AsyncEdge.Tests.null_raises_case
#print axioms JsProof.Test262.AsyncEdge.Tests.null_raises_read
#print axioms JsProof.Test262.AsyncEdge.Tests.null_raises_refuted
#print axioms JsProof.Test262.AsyncEdge.Tests.null_non_callable_case
#print axioms JsProof.Test262.AsyncEdge.Tests.null_non_callable_read
#print axioms JsProof.Test262.AsyncEdge.Tests.null_non_callable_refuted
#print axioms JsProof.Test262.AsyncEdge.Tests.null_wrong_iteration_case
#print axioms JsProof.Test262.AsyncEdge.Tests.null_wrong_iteration_read
#print axioms JsProof.Test262.AsyncEdge.Tests.null_wrong_iteration_refuted
#print axioms JsProof.Test262.AsyncEdge.Tests.null_wrong_gets_case
#print axioms JsProof.Test262.AsyncEdge.Tests.null_wrong_gets_read
#print axioms JsProof.Test262.AsyncEdge.Tests.null_wrong_gets_refuted
#print axioms JsProof.Test262.AsyncEdge.Tests.null_getter_line_case
#print axioms JsProof.Test262.AsyncEdge.Tests.null_throw_line_case
#print axioms JsProof.Test262.AsyncEdge.Tests.null_next_line_case
#print axioms JsProof.Test262.AsyncEdge.Tests.null_skip_break_case
#print axioms JsProof.Test262.AsyncEdge.Tests.null_misbound_case
#print axioms JsProof.Test262.AsyncEdge.Tests.null_non_async_case
#print axioms JsProof.Test262.AsyncEdge.Tests.null_extra_done_case
