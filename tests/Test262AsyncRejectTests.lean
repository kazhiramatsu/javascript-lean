import Test262Reflexivity
import Test262AsyncReject
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.AsyncReject.Tests


private def readSource (text : String) : Option Program := do
  let .ok ts := lexAll text | none
  parse ts

private def outcome (p : Program) : Option String := do
  let f ← running p
  let c ← client p f
  let s ← launch p.source reason
  let hist := plan p.source p.listener (retry c)
  let t ← AsyncDelegate.execute s hist
  guard (t.host = none ∧ t.tasks.queue = [])
  if !sync p f then return "synchronous"
  match t.tasks.unhandled,hist.filterMap (report p.listener) with
  | [],[.scalar .undef] => return "success"
  | [],[.testError 18] => return "assertion"
  | [slot],[] => do
    guard (slot = p.source.base+1)
    return "unhandled"
  | _,_ => none

private def verdict (src : String) : Option (Bool × String) := do
  let p ← readSource src
  return (p.check,← outcome p)

private def src_inline_ok := "let error=new Error();var callCount=0;async function* gen(){callCount+=1;yield Promise.reject(error);yield 'later';}var iter=gen();iter.next().then(()=>{throw new Test262Error('unexpected');},rejectValue=>{assert.sameValue(rejectValue,error);iter.next().then(({done,value})=>{assert.sameValue(done,true);assert.sameValue(value,undefined);}).then($DONE,$DONE);}).catch($DONE);assert.sameValue(callCount,1);"
theorem inline_ok : verdict src_inline_ok = some (true,"success") := by kernel_rfl

private def src_separate_ok := "let error=new Error();var callCount=0;async function* gen(){callCount+=1;yield Promise.reject(error);yield 'later';}var iter=gen();iter.next().then(()=>{throw new Test262Error('unexpected');}).catch(rejectValue=>{assert.sameValue(rejectValue,error);iter.next().then(({done,value})=>{assert.sameValue(done,true);assert.sameValue(value,undefined);}).then($DONE,$DONE);});assert.sameValue(callCount,1);"
theorem separate_ok : verdict src_separate_ok = some (true,"success") := by kernel_rfl

private def src_extra_ok := "let error=new Error();async function* readFile(){yield Promise.reject(error);yield 'later';}var callCount=0;async function* gen(){callCount+=1;yield* readFile();}var iter=gen();iter.next().then(()=>{throw new Test262Error('unexpected');},rejectValue=>{assert.sameValue(rejectValue,error);iter.next().then(({done,value})=>{assert.sameValue(done,true);assert.sameValue(value,undefined);}).then($DONE,$DONE);},$DONE).catch($DONE);assert.sameValue(callCount,1);"
theorem extra_ok : verdict src_extra_ok = some (true,"success") := by kernel_rfl

private def src_array_loop := "let error=new Error();let iterable=[Promise.reject(error),'later'];var callCount=0;async function* gen(){callCount+=1;for await(let value of iterable){yield value;}}var iter=gen();iter.next().then(()=>{throw new Test262Error('unexpected');},rejectValue=>{assert.sameValue(rejectValue,error);iter.next().then(({done,value})=>{assert.sameValue(done,true);assert.sameValue(value,undefined);}).then($DONE,$DONE);}).catch($DONE);assert.sameValue(callCount,1);"
theorem array_loop : verdict src_array_loop = some (true,"success") := by kernel_rfl

private def src_array_delegated := "let error=new Error();let iterable=[Promise.reject(error),'later'];var callCount=0;async function* gen(){callCount+=1;yield* iterable;}var iter=gen();iter.next().then(()=>{throw new Test262Error('unexpected');}).catch(rejectValue=>{assert.sameValue(rejectValue,error);iter.next().then(({done,value})=>{assert.sameValue(done,true);assert.sameValue(value,undefined);}).then($DONE,$DONE);});assert.sameValue(callCount,1);"
theorem array_delegated : verdict src_array_delegated = some (true,"success") := by kernel_rfl

private def src_thrown_expression := "var obj={};var abrupt=function(){throw obj;};var callCount=0;async function* gen(){callCount+=1;yield* abrupt();throw new Test262Error('never');}var iter=gen();iter.next().then(()=>{throw new Test262Error('unexpected');},v=>{assert.sameValue(v,obj);iter.next().then(({done,value})=>{assert.sameValue(done,true);assert.sameValue(value,undefined);}).then($DONE,$DONE);}).catch($DONE);assert.sameValue(callCount,1);"
theorem thrown_expression : verdict src_thrown_expression = some (true,"success") := by kernel_rfl

private def src_nested_loop := "let error=new Error();async function* readFile(){yield Promise.reject(error);yield 'later';}var callCount=0;async function* gen(){callCount+=1;for await(let line of readFile()){yield line;}}var iter=gen();iter.next().then(()=>{throw new Test262Error('unexpected');}).catch(rejectValue=>{assert.sameValue(rejectValue,error);iter.next().then(({done,value})=>{assert.sameValue(done,true);assert.sameValue(value,undefined);}).then($DONE,$DONE);});assert.sameValue(callCount,1);"
theorem nested_loop : verdict src_nested_loop = some (true,"success") := by kernel_rfl

private def src_wrong_inline := "let error=new Error();var callCount=0;async function* gen(){callCount+=1;yield Promise.reject(error);yield 'later';}var iter=gen();iter.next().then(()=>{throw new Test262Error('unexpected');},rejectValue=>{assert.sameValue(rejectValue.constructor,TypeError);iter.next().then(({done,value})=>{assert.sameValue(done,true);assert.sameValue(value,undefined);}).then($DONE,$DONE);}).catch($DONE);assert.sameValue(callCount,1);"
theorem wrong_inline : verdict src_wrong_inline = some (false,"assertion") := by kernel_rfl

private def src_wrong_separate := "let error=new Error();var callCount=0;async function* gen(){callCount+=1;yield Promise.reject(error);yield 'later';}var iter=gen();iter.next().then(()=>{throw new Test262Error('unexpected');}).catch(rejectValue=>{assert.sameValue(rejectValue.constructor,TypeError);iter.next().then(({done,value})=>{assert.sameValue(done,true);assert.sameValue(value,undefined);}).then($DONE,$DONE);});assert.sameValue(callCount,1);"
theorem wrong_separate : verdict src_wrong_separate = some (false,"unhandled") := by kernel_rfl

private def src_wrong_extra := "let error=new Error();async function* readFile(){yield Promise.reject(error);yield 'later';}var callCount=0;async function* gen(){callCount+=1;yield* readFile();}var iter=gen();iter.next().then(()=>{throw new Test262Error('unexpected');},rejectValue=>{assert.sameValue(rejectValue.constructor,TypeError);iter.next().then(({done,value})=>{assert.sameValue(done,true);assert.sameValue(value,undefined);}).then($DONE,$DONE);},$DONE).catch($DONE);assert.sameValue(callCount,1);"
theorem wrong_extra : verdict src_wrong_extra = some (false,"assertion") := by kernel_rfl

private def src_wrong_loop := "let error=new Error();let iterable=[Promise.reject(error),'later'];var callCount=0;async function* gen(){callCount+=1;for await(let value of iterable){yield value;}}var iter=gen();iter.next().then(()=>{throw new Test262Error('unexpected');},rejectValue=>{assert.sameValue(rejectValue.constructor,TypeError);iter.next().then(({done,value})=>{assert.sameValue(done,true);assert.sameValue(value,undefined);}).then($DONE,$DONE);}).catch($DONE);assert.sameValue(callCount,1);"
theorem wrong_loop : verdict src_wrong_loop = some (false,"assertion") := by kernel_rfl

private def src_wrong_delegated := "let error=new Error();let iterable=[Promise.reject(error),'later'];var callCount=0;async function* gen(){callCount+=1;yield* iterable;}var iter=gen();iter.next().then(()=>{throw new Test262Error('unexpected');}).catch(rejectValue=>{assert.sameValue(rejectValue.constructor,TypeError);iter.next().then(({done,value})=>{assert.sameValue(done,true);assert.sameValue(value,undefined);}).then($DONE,$DONE);});assert.sameValue(callCount,1);"
theorem wrong_delegated : verdict src_wrong_delegated = some (false,"unhandled") := by kernel_rfl

private def src_wrong_expression := "var obj={};var abrupt=function(){throw obj;};var callCount=0;async function* gen(){callCount+=1;yield* abrupt();throw new Test262Error('never');}var iter=gen();iter.next().then(()=>{throw new Test262Error('unexpected');},v=>{assert.sameValue(v.constructor,TypeError);iter.next().then(({done,value})=>{assert.sameValue(done,true);assert.sameValue(value,undefined);}).then($DONE,$DONE);}).catch($DONE);assert.sameValue(callCount,1);"
theorem wrong_expression : verdict src_wrong_expression = some (false,"assertion") := by kernel_rfl

private def src_wrong_count := "let error=new Error();var callCount=0;async function* gen(){callCount+=1;yield Promise.reject(error);yield 'later';}var iter=gen();iter.next().then(()=>{throw new Test262Error('unexpected');},rejectValue=>{assert.sameValue(rejectValue,error);iter.next().then(({done,value})=>{assert.sameValue(done,true);assert.sameValue(value,undefined);}).then($DONE,$DONE);}).catch($DONE);assert.sameValue(callCount,0);"
theorem wrong_count : verdict src_wrong_count = some (false,"synchronous") := by kernel_rfl

private def src_yield_break := "let error=new Error();var callCount=0;async function* gen(){callCount+=1;yield\nPromise.reject(error);yield 'later';}var iter=gen();iter.next().then(()=>{throw new Test262Error('unexpected');},rejectValue=>{assert.sameValue(rejectValue,error);iter.next().then(({done,value})=>{assert.sameValue(done,true);assert.sameValue(value,undefined);}).then($DONE,$DONE);}).catch($DONE);assert.sameValue(callCount,1);"
theorem yield_break : readSource src_yield_break = none := by kernel_rfl

private def src_delegate_break := "let error=new Error();let iterable=[Promise.reject(error),'later'];var callCount=0;async function* gen(){callCount+=1;yield/*\n*/* iterable;}var iter=gen();iter.next().then(()=>{throw new Test262Error('unexpected');}).catch(rejectValue=>{assert.sameValue(rejectValue,error);iter.next().then(({done,value})=>{assert.sameValue(done,true);assert.sameValue(value,undefined);}).then($DONE,$DONE);});assert.sameValue(callCount,1);"
theorem delegate_break : readSource src_delegate_break = none := by kernel_rfl

private def src_throw_break := "var obj={};var abrupt=function(){throw\nobj;};var callCount=0;async function* gen(){callCount+=1;yield* abrupt();throw new Test262Error('never');}var iter=gen();iter.next().then(()=>{throw new Test262Error('unexpected');},v=>{assert.sameValue(v,obj);iter.next().then(({done,value})=>{assert.sameValue(done,true);assert.sameValue(value,undefined);}).then($DONE,$DONE);}).catch($DONE);assert.sameValue(callCount,1);"
theorem throw_break : readSource src_throw_break = none := by kernel_rfl

private def src_nested_newline := "let error=new Error();async\nfunction* readFile(){yield Promise.reject(error);yield 'later';}var callCount=0;async function* gen(){callCount+=1;yield* readFile();}var iter=gen();iter.next().then(()=>{throw new Test262Error('unexpected');},rejectValue=>{assert.sameValue(rejectValue,error);iter.next().then(({done,value})=>{assert.sameValue(done,true);assert.sameValue(value,undefined);}).then($DONE,$DONE);},$DONE).catch($DONE);assert.sameValue(callCount,1);"
theorem nested_newline : readSource src_nested_newline = none := by kernel_rfl

private def src_arrow_break := "let error=new Error();var callCount=0;async function* gen(){callCount+=1;yield Promise.reject(error);yield 'later';}var iter=gen();iter.next().then(()\n=>{throw new Test262Error('unexpected');},rejectValue=>{assert.sameValue(rejectValue,error);iter.next().then(({done,value})=>{assert.sameValue(done,true);assert.sameValue(value,undefined);}).then($DONE,$DONE);}).catch($DONE);assert.sameValue(callCount,1);"
theorem arrow_break : readSource src_arrow_break = none := by kernel_rfl

private def src_out_of_scope := "let error=new Error();let iterable=[Promise.reject(error),'later'];var callCount=0;async function* gen(){callCount+=1;for await(let value of iterable){yield line;}}var iter=gen();iter.next().then(()=>{throw new Test262Error('unexpected');},rejectValue=>{assert.sameValue(rejectValue,error);iter.next().then(({done,value})=>{assert.sameValue(done,true);assert.sameValue(value,undefined);}).then($DONE,$DONE);}).catch($DONE);assert.sameValue(callCount,1);"
theorem out_of_scope : readSource src_out_of_scope = none := by kernel_rfl

private def src_wrong_iterator := "let error=new Error();async function* readFile(){yield Promise.reject(error);yield 'later';}var callCount=0;async function* gen(){callCount+=1;yield* iterable;}var iter=gen();iter.next().then(()=>{throw new Test262Error('unexpected');},rejectValue=>{assert.sameValue(rejectValue,error);iter.next().then(({done,value})=>{assert.sameValue(done,true);assert.sameValue(value,undefined);}).then($DONE,$DONE);},$DONE).catch($DONE);assert.sameValue(callCount,1);"
theorem wrong_iterator : readSource src_wrong_iterator = none := by kernel_rfl

private def src_unbound_reason := "let error=new Error();var callCount=0;async function* gen(){callCount+=1;yield Promise.reject(missing);yield 'later';}var iter=gen();iter.next().then(()=>{throw new Test262Error('unexpected');},rejectValue=>{assert.sameValue(rejectValue,error);iter.next().then(({done,value})=>{assert.sameValue(done,true);assert.sameValue(value,undefined);}).then($DONE,$DONE);}).catch($DONE);assert.sameValue(callCount,1);"
theorem unbound_reason : readSource src_unbound_reason = none := by kernel_rfl

private def src_unbound_handler := "let error=new Error();var callCount=0;async function* gen(){callCount+=1;yield Promise.reject(error);yield 'later';}var iter=gen();iter.next().then(()=>{throw new Test262Error('unexpected');},rejectValue=>{assert.sameValue(rejectValue,obj);iter.next().then(({done,value})=>{assert.sameValue(done,true);assert.sameValue(value,undefined);}).then($DONE,$DONE);}).catch($DONE);assert.sameValue(callCount,1);"
theorem unbound_handler : readSource src_unbound_handler = none := by kernel_rfl

private def src_other_reject := "let error=new Error();var callCount=0;async function* gen(){callCount+=1;yield Promise.resolve(error);yield 'later';}var iter=gen();iter.next().then(()=>{throw new Test262Error('unexpected');},rejectValue=>{assert.sameValue(rejectValue,error);iter.next().then(({done,value})=>{assert.sameValue(done,true);assert.sameValue(value,undefined);}).then($DONE,$DONE);}).catch($DONE);assert.sameValue(callCount,1);"
theorem other_reject : readSource src_other_reject = none := by kernel_rfl

private def src_unexpected_extra := "let error=new Error();async function* readFile(){yield Promise.reject(error);yield 'later';}var callCount=0;async function* gen(){callCount+=1;yield* readFile();}var iter=gen();iter.next().then(()=>{throw new Test262Error('unexpected');},rejectValue=>{assert.sameValue(rejectValue,error);iter.next().then(({done,value})=>{assert.sameValue(done,true);assert.sameValue(value,undefined);}).then($DONE,$DONE);},ignored).catch($DONE);assert.sameValue(callCount,1);"
theorem unexpected_extra : readSource src_unexpected_extra = none := by kernel_rfl

private def src_missing_nested := "let error=new Error();var callCount=0;async function* gen(){callCount+=1;yield Promise.reject(error);yield 'later';}var iter=gen();iter.next().then(()=>{throw new Test262Error('unexpected');},rejectValue=>{assert.sameValue(rejectValue,error);then(({done,value})=>{assert.sameValue(done,true);assert.sameValue(value,undefined);}).then($DONE,$DONE);}).catch($DONE);assert.sameValue(callCount,1);"
theorem missing_nested : readSource src_missing_nested = none := by kernel_rfl

private def src_malformed_next := "let error=new Error();var callCount=0;async function* gen(){callCount+=1;yield Promise.reject(error);yield 'later';}var iter=gen();iter.next(3).then(()=>{throw new Test262Error('unexpected');},rejectValue=>{assert.sameValue(rejectValue,error);iter.next().then(({done,value})=>{assert.sameValue(done,true);assert.sameValue(value,undefined);}).then($DONE,$DONE);}).catch($DONE);assert.sameValue(callCount,1);"
theorem malformed_next : readSource src_malformed_next = none := by kernel_rfl

private def src_skip_value := "let error=new Error();var callCount=0;async function* gen(){callCount+=1;yield Promise.reject(error);yield 'later';}var iter=gen();iter.next().then(()=>{throw new Test262Error('unexpected');},rejectValue=>{assert.sameValue(rejectValue,error);iter.next().then(({done,value})=>{assert.sameValue(done,true);}).then($DONE,$DONE);}).catch($DONE);assert.sameValue(callCount,1);"
theorem skip_value : readSource src_skip_value = none := by kernel_rfl

private def src_skipped_done := "let error=new Error();var callCount=0;async function* gen(){callCount+=1;yield Promise.reject(error);yield 'later';}var iter=gen();iter.next().then(()=>{throw new Test262Error('unexpected');},rejectValue=>{assert.sameValue(rejectValue,error);iter.next().then(({done,value})=>{assert.sameValue(done,true);assert.sameValue(value,undefined);}).then($DONE);}).catch($DONE);assert.sameValue(callCount,1);"
theorem skipped_done : readSource src_skipped_done = none := by kernel_rfl

private def src_wrong_close := "let error=new Error();var callCount=0;async function* gen(){callCount+=1;yield Promise.reject(error);yield 'later';}var iter=gen();iter.next().then(()=>{throw new Test262Error('unexpected');},rejectValue=>{assert.sameValue(rejectValue,error);iter.next().then(({done,value})=>{assert.sameValue(done,false);assert.sameValue(value,undefined);}).then($DONE,$DONE);}).catch($DONE);assert.sameValue(callCount,1);"
theorem wrong_close : readSource src_wrong_close = none := by kernel_rfl

private def src_side_effect := "let error=new Error();async function* readFile(){yield Promise.reject(error);yield sideEffect();}var callCount=0;async function* gen(){callCount+=1;yield* readFile();}var iter=gen();iter.next().then(()=>{throw new Test262Error('unexpected');},rejectValue=>{assert.sameValue(rejectValue,error);iter.next().then(({done,value})=>{assert.sameValue(done,true);assert.sameValue(value,undefined);}).then($DONE,$DONE);},$DONE).catch($DONE);assert.sameValue(callCount,1);"
theorem side_effect : readSource src_side_effect = none := by kernel_rfl

private def src_altered_array := "let error=new Error();let iterable=[Promise.reject(error),Promise.resolve(1)];var callCount=0;async function* gen(){callCount+=1;for await(let value of iterable){yield value;}}var iter=gen();iter.next().then(()=>{throw new Test262Error('unexpected');},rejectValue=>{assert.sameValue(rejectValue,error);iter.next().then(({done,value})=>{assert.sameValue(done,true);assert.sameValue(value,undefined);}).then($DONE,$DONE);}).catch($DONE);assert.sameValue(callCount,1);"
theorem altered_array : readSource src_altered_array = none := by kernel_rfl

private def src_shadowed := "var Promise={};let error=new Error();let iterable=[Promise.reject(error),'later'];var callCount=0;async function* gen(){callCount+=1;for await(let value of iterable){yield value;}}var iter=gen();iter.next().then(()=>{throw new Test262Error('unexpected');},rejectValue=>{assert.sameValue(rejectValue,error);iter.next().then(({done,value})=>{assert.sameValue(done,true);assert.sameValue(value,undefined);}).then($DONE,$DONE);}).catch($DONE);assert.sameValue(callCount,1);"
theorem shadowed : readSource src_shadowed = none := by kernel_rfl

private def src_double_done := "let error=new Error();var callCount=0;async function* gen(){callCount+=1;yield Promise.reject(error);yield 'later';}var iter=gen();iter.next().then(()=>{throw new Test262Error('unexpected');},rejectValue=>{assert.sameValue(rejectValue,error);iter.next().then(({done,value})=>{assert.sameValue(done,true);assert.sameValue(value,undefined);}).then($DONE,$DONE);}).catch($DONE);assert.sameValue(callCount,1);$DONE();"
theorem double_done : readSource src_double_done = none := by kernel_rfl

-- A separate catch shifts the check one reaction later. The successful
-- histories have the same number of jobs because inlineThen also has a
-- final pass-through catch.
theorem catch_displacement (src : Source) (extra : Bool) :
    firstCheck .separate src.links.length =
      firstCheck (.inlineThen extra) src.links.length + 1 ∧
    (plan src .separate true).length = (plan src (.inlineThen extra) true).length := by
  constructor
  · rfl
  · rw [plan,plan,List.length_append,List.length_append]
    rfl

theorem wrong_check_leaves_unhandled (src : Source) :
    ∃ s t, launch src reason = some s ∧
      AsyncDelegate.Runs s (plan src .separate false) t ∧
      t.tasks.unhandled = [src.base+1] ∧
      (plan src .separate false).filterMap (report .separate) = [] := by
  obtain ⟨s,t,started,ran,h⟩ := total src .separate false
  exact ⟨s,t,started,ran,missed h⟩

theorem no_extra_argument_change (src : Source) (ok : Bool) :
    plan src (.inlineThen true) ok = plan src (.inlineThen false) ok := rfl

end JsProof.Test262.AsyncReject.Tests

#print axioms JsProof.Test262.AsyncReject.Tokens
#print axioms JsProof.Test262.AsyncReject.Reader
#print axioms JsProof.Test262.AsyncReject.lexAll
#print axioms JsProof.Test262.AsyncReject.Producer
#print axioms JsProof.Test262.AsyncReject.Use
#print axioms JsProof.Test262.AsyncReject.Source
#print axioms JsProof.Test262.AsyncReject.Listener
#print axioms JsProof.Test262.AsyncReject.Program
#print axioms JsProof.Test262.AsyncReject.Prelude
#print axioms JsProof.Test262.AsyncReject.raiseCall
#print axioms JsProof.Test262.AsyncReject.afterYield
#print axioms JsProof.Test262.AsyncReject.unreachableLiteral
#print axioms JsProof.Test262.AsyncReject.rejectedYield
#print axioms JsProof.Test262.AsyncReject.nested
#print axioms JsProof.Test262.AsyncReject.array
#print axioms JsProof.Test262.AsyncReject.throwExpr
#print axioms JsProof.Test262.AsyncReject.prelude
#print axioms JsProof.Test262.AsyncReject.acquire
#print axioms JsProof.Test262.AsyncReject.useIterator
#print axioms JsProof.Test262.AsyncReject.body
#print axioms JsProof.Test262.AsyncReject.no_yield_asi
#print axioms JsProof.Test262.AsyncReject.classBody
#print axioms JsProof.Test262.AsyncReject.expression
#print axioms JsProof.Test262.AsyncReject.wrapper
#print axioms JsProof.Test262.AsyncReject.second
#print axioms JsProof.Test262.AsyncReject.handler
#print axioms JsProof.Test262.AsyncReject.listeners
#print axioms JsProof.Test262.AsyncReject.parse
#print axioms JsProof.Test262.AsyncReject.Layer
#print axioms JsProof.Test262.AsyncReject.Link
#print axioms JsProof.Test262.AsyncReject.Event
#print axioms JsProof.Test262.AsyncReject.Use.arguments
#print axioms JsProof.Test262.AsyncReject.pristine
#print axioms JsProof.Test262.AsyncReject.returnKey
#print axioms JsProof.Test262.AsyncReject.returnLookup
#print axioms JsProof.Test262.AsyncReject.return_absent
#print axioms JsProof.Test262.AsyncReject.close
#print axioms JsProof.Test262.AsyncReject.close_preserves
#print axioms JsProof.Test262.AsyncReject.Forward
#print axioms JsProof.Test262.AsyncReject.forward_iff
#print axioms JsProof.Test262.AsyncReject.Chain
#print axioms JsProof.Test262.AsyncReject.Link.after
#print axioms JsProof.Test262.AsyncReject.Link.job
#print axioms JsProof.Test262.AsyncReject.Cascade
#print axioms JsProof.Test262.AsyncReject.jobs
#print axioms JsProof.Test262.AsyncReject.events
#print axioms JsProof.Test262.AsyncReject.cascade
#print axioms JsProof.Test262.AsyncReject.Cascade.outputs
#print axioms JsProof.Test262.AsyncReject.Cascade.unique
#print axioms JsProof.Test262.AsyncReject.Cascade.steps
#print axioms JsProof.Test262.AsyncReject.Source.first
#print axioms JsProof.Test262.AsyncReject.Source.outer
#print axioms JsProof.Test262.AsyncReject.Source.base
#print axioms JsProof.Test262.AsyncReject.Source.links
#print axioms JsProof.Test262.AsyncReject.Source.connected
#print axioms JsProof.Test262.AsyncReject.Source.sync
#print axioms JsProof.Test262.AsyncReject.Source.trace
#print axioms JsProof.Test262.AsyncReject.Source.prepare
#print axioms JsProof.Test262.AsyncReject.Source.register
#print axioms JsProof.Test262.AsyncReject.launch
#print axioms JsProof.Test262.AsyncReject.Event.request
#print axioms JsProof.Test262.AsyncReject.Event.notified
#print axioms JsProof.Test262.AsyncReject.Event.close
#print axioms JsProof.Test262.AsyncReject.Event.escaped
#print axioms JsProof.Test262.AsyncReject.requests
#print axioms JsProof.Test262.AsyncReject.Source.order
#print axioms JsProof.Test262.AsyncReject.Source.closed
#print axioms JsProof.Test262.AsyncReject.Source.stopped
#print axioms JsProof.Test262.AsyncReject.reason
#print axioms JsProof.Test262.AsyncReject.running
#print axioms JsProof.Test262.AsyncReject.active
#print axioms JsProof.Test262.AsyncReject.started
#print axioms JsProof.Test262.AsyncReject.closed
#print axioms JsProof.Test262.AsyncReject.client
#print axioms JsProof.Test262.AsyncReject.observed
#print axioms JsProof.Test262.AsyncReject.result
#print axioms JsProof.Test262.AsyncReject.retry
#print axioms JsProof.Test262.AsyncReject.comparison
#print axioms JsProof.Test262.AsyncReject.sync
#print axioms JsProof.Test262.AsyncReject.sync_iff
#print axioms JsProof.Test262.AsyncReject.forwarded
#print axioms JsProof.Test262.AsyncReject.replies
#print axioms JsProof.Test262.AsyncReject.plan
#print axioms JsProof.Test262.AsyncReject.report
#print axioms JsProof.Test262.AsyncReject.reports
#print axioms JsProof.Test262.AsyncReject.unhandled
#print axioms JsProof.Test262.AsyncReject.ignore_extra
#print axioms JsProof.Test262.AsyncReject.notifications
#print axioms JsProof.Test262.AsyncReject.reports_iff
#print axioms JsProof.Test262.AsyncReject.approvals
#print axioms JsProof.Test262.AsyncReject.receipts
#print axioms JsProof.Test262.AsyncReject.Finished
#print axioms JsProof.Test262.AsyncReject.total
#print axioms JsProof.Test262.AsyncReject.unique
#print axioms JsProof.Test262.AsyncReject.complete_iff
#print axioms JsProof.Test262.AsyncReject.missed
#print axioms JsProof.Test262.AsyncReject.acceptable
#print axioms JsProof.Test262.AsyncReject.Program.check
#print axioms JsProof.Test262.AsyncReject.Execution
#print axioms JsProof.Test262.AsyncReject.Program.Passes
#print axioms JsProof.Test262.AsyncReject.Program.Contract
#print axioms JsProof.Test262.AsyncReject.Program.check_contract
#print axioms JsProof.Test262.AsyncReject.Execution.final
#print axioms JsProof.Test262.AsyncReject.Execution.passed
#print axioms JsProof.Test262.AsyncReject.Program.passes_iff
#print axioms JsProof.Test262.AsyncReject.Program.check_iff
#print axioms JsProof.Test262.AsyncReject.Program.refuted
#print axioms JsProof.Test262.AsyncReject.observerJobs
#print axioms JsProof.Test262.AsyncReject.firstCheck
#print axioms JsProof.Test262.AsyncReject.tag
#print axioms JsProof.Test262.AsyncReject.reaction_order
#print axioms JsProof.Test262.AsyncReject.handlerTag
#print axioms JsProof.Test262.AsyncReject.reaction
#print axioms JsProof.Test262.AsyncReject.handler_receives
#print axioms JsProof.Test262.AsyncReject.Post
#print axioms JsProof.Test262.AsyncReject.effects
#print axioms JsProof.Test262.AsyncReject.Pass
#print axioms JsProof.Test262.AsyncReject.pass
#print axioms JsProof.Test262.AsyncReject.Pass.effects
#print axioms JsProof.Test262.AsyncReject.Tests.inline_ok
#print axioms JsProof.Test262.AsyncReject.Tests.separate_ok
#print axioms JsProof.Test262.AsyncReject.Tests.extra_ok
#print axioms JsProof.Test262.AsyncReject.Tests.array_loop
#print axioms JsProof.Test262.AsyncReject.Tests.array_delegated
#print axioms JsProof.Test262.AsyncReject.Tests.thrown_expression
#print axioms JsProof.Test262.AsyncReject.Tests.nested_loop
#print axioms JsProof.Test262.AsyncReject.Tests.wrong_inline
#print axioms JsProof.Test262.AsyncReject.Tests.wrong_separate
#print axioms JsProof.Test262.AsyncReject.Tests.wrong_extra
#print axioms JsProof.Test262.AsyncReject.Tests.wrong_loop
#print axioms JsProof.Test262.AsyncReject.Tests.wrong_delegated
#print axioms JsProof.Test262.AsyncReject.Tests.wrong_expression
#print axioms JsProof.Test262.AsyncReject.Tests.wrong_count
#print axioms JsProof.Test262.AsyncReject.Tests.yield_break
#print axioms JsProof.Test262.AsyncReject.Tests.delegate_break
#print axioms JsProof.Test262.AsyncReject.Tests.throw_break
#print axioms JsProof.Test262.AsyncReject.Tests.nested_newline
#print axioms JsProof.Test262.AsyncReject.Tests.arrow_break
#print axioms JsProof.Test262.AsyncReject.Tests.out_of_scope
#print axioms JsProof.Test262.AsyncReject.Tests.wrong_iterator
#print axioms JsProof.Test262.AsyncReject.Tests.unbound_reason
#print axioms JsProof.Test262.AsyncReject.Tests.unbound_handler
#print axioms JsProof.Test262.AsyncReject.Tests.other_reject
#print axioms JsProof.Test262.AsyncReject.Tests.unexpected_extra
#print axioms JsProof.Test262.AsyncReject.Tests.missing_nested
#print axioms JsProof.Test262.AsyncReject.Tests.malformed_next
#print axioms JsProof.Test262.AsyncReject.Tests.skip_value
#print axioms JsProof.Test262.AsyncReject.Tests.skipped_done
#print axioms JsProof.Test262.AsyncReject.Tests.wrong_close
#print axioms JsProof.Test262.AsyncReject.Tests.side_effect
#print axioms JsProof.Test262.AsyncReject.Tests.altered_array
#print axioms JsProof.Test262.AsyncReject.Tests.shadowed
#print axioms JsProof.Test262.AsyncReject.Tests.double_done
#print axioms JsProof.Test262.AsyncReject.Tests.catch_displacement
#print axioms JsProof.Test262.AsyncReject.Tests.wrong_check_leaves_unhandled
#print axioms JsProof.Test262.AsyncReject.Tests.no_extra_argument_change
