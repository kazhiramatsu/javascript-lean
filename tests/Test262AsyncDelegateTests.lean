import Test262Reflexivity
import Test262AsyncDelegate
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.AsyncDelegate.Tests


/- Program.check is the certificate guard. outcome records the exact
   notification in a second pass so an evaluator failure cannot count
   as a negative example. -/
private def readSource (src : String) : Option Program := do
  let .ok ts := lexAll src | none
  parse ts

private def outcome (p : Program) : Option String := do
  let some o := activate p | none
  let some t := advance p.setup o | none
  let some c := client p o t | none
  let some a := t.opening p | none
  let some last := execute a (t.timeline c) | none
  guard (clean last)
  let [value] := (t.timeline c).filterMap Step.notification | none
  if !syncCheck p o then return "synchronous"
  match value with
  | .scalar .undef => return "success"
  | .testError 18 => return "assertion"
  | .object 3 => return "reason"
  | .object 5 => return "TypeError"
  | _ => none

private def verdict (src : String) : Option (Bool × String) := do
  let p ← readSource src
  return (p.check, ← outcome p)

private def src_yield_ok := "var reason={}; var obj={ [Symbol.asyncIterator](){return {next(){return {then:null,value:7,done:false};}};}}; var callCount=0; async function* gen(){callCount+=1;yield* obj;throw new Test262Error('past');} var iter=gen(); iter.next().then(({value,done})=>{assert.sameValue(value,7);assert.sameValue(done,false);}).then($DONE,$DONE); assert.sameValue(callCount,1);"
theorem yield_ok : verdict src_yield_ok = some (true,"success") := by kernel_rfl

private def src_then_throws := "var reason={}; var obj={ [Symbol.asyncIterator](){return {next(){return {then(){throw reason;}};}};}}; var callCount=0; async function* gen(){callCount+=1;yield* obj;throw new Test262Error('past');} var iter=gen(); iter.next().then(()=>{throw new Test262Error('fulfilled');},v=>{assert.sameValue(v,reason);iter.next().then(({done,value})=>{assert.sameValue(done,true);assert.sameValue(value,undefined);}).then($DONE,$DONE);}).catch($DONE); assert.sameValue(callCount,1);"
theorem then_throws : verdict src_then_throws = some (true,"success") := by kernel_rfl

private def src_getter_throws := "var reason={}; var obj={ [Symbol.asyncIterator](){return {next(){return {get then(){throw reason;}};}};}}; var callCount=0; async function* gen(){callCount+=1;yield* obj;throw new Test262Error('past');} var iter=gen(); iter.next().then(()=>{throw new Test262Error('fulfilled');},v=>{assert.sameValue(v,reason);iter.next().then(({done,value})=>{assert.sameValue(done,true);assert.sameValue(value,undefined);}).then($DONE,$DONE);}).catch($DONE); assert.sameValue(callCount,1);"
theorem getter_throws : verdict src_getter_throws = some (true,"success") := by kernel_rfl

private def src_sync_closed := "var obj={[Symbol.iterator]:7}; var callCount=0; async function* gen(){callCount+=1;yield* obj;throw new Test262Error('past');} var iter=gen(); iter.next().then(()=>{throw new Test262Error('fulfilled');},v=>{assert.sameValue(v.constructor,TypeError);iter.next().then(({done,value})=>{assert.sameValue(done,true);assert.sameValue(value,undefined);}).then($DONE,$DONE);}).catch($DONE); assert.sameValue(callCount,1);"
theorem sync_closed : verdict src_sync_closed = some (true,"success") := by kernel_rfl

private def src_getter_count := "var calls=0; var reason={}; var obj={[Symbol.iterator](){throw reason;},get [Symbol.asyncIterator](){calls+=1;return null;}}; var callCount=0; async function* gen(){callCount+=1;yield* obj;throw new Test262Error('past');} var iter=gen(); iter.next().then(()=>{throw new Test262Error('fulfilled');},v=>{assert.sameValue(v,reason);assert.sameValue(calls,1);iter.next().then(({done,value})=>{assert.sameValue(done,true);assert.sameValue(value,undefined);}).then($DONE,$DONE);}).catch($DONE); assert.sameValue(callCount,1);"
theorem getter_count : verdict src_getter_count = some (true,"success") := by kernel_rfl

private def src_safe_limit := "var reason={}; var obj={ [Symbol.asyncIterator](){return {next(){return {then:null,value:9007199254740991,done:false};}};}}; var callCount=0; async function* gen(){callCount+=1;yield* obj;throw new Test262Error('past');} var iter=gen(); iter.next().then(({value,done})=>{assert.sameValue(value,9007199254740991);assert.sameValue(done,false);}).then($DONE,$DONE); assert.sameValue(callCount,1);"
theorem safe_limit : verdict src_safe_limit = some (true,"success") := by kernel_rfl

private def src_poison_unused := "Number.prototype.then=function(){throw new Test262Error('called');};var reason={}; var obj={ [Symbol.asyncIterator](){return {next(){return 5;}};}}; var callCount=0; async function* gen(){callCount+=1;yield* obj;throw new Test262Error('past');} var iter=gen(); iter.next().then(()=>{throw new Test262Error('fulfilled');},v=>{assert.sameValue(v.constructor,TypeError);iter.next().then(({done,value})=>{assert.sameValue(done,true);assert.sameValue(value,undefined);}).then($DONE,$DONE);}).catch($DONE); assert.sameValue(callCount,1);"
theorem poison_unused : verdict src_poison_unused = some (true,"success") := by kernel_rfl

private def src_wrong_type := "var reason={}; var obj={ [Symbol.asyncIterator](){return {next(){return {then(){throw reason;}};}};}}; var callCount=0; async function* gen(){callCount+=1;yield* obj;throw new Test262Error('past');} var iter=gen(); iter.next().then(()=>{throw new Test262Error('fulfilled');},v=>{assert.sameValue(v.constructor,TypeError);iter.next().then(({done,value})=>{assert.sameValue(done,true);assert.sameValue(value,undefined);}).then($DONE,$DONE);}).catch($DONE); assert.sameValue(callCount,1);"
theorem wrong_type : verdict src_wrong_type = some (false,"assertion") := by kernel_rfl

private def src_wrong_identity := "var reason={};var obj={[Symbol.iterator]:7}; var callCount=0; async function* gen(){callCount+=1;yield* obj;throw new Test262Error('past');} var iter=gen(); iter.next().then(()=>{throw new Test262Error('fulfilled');},v=>{assert.sameValue(v,reason);iter.next().then(({done,value})=>{assert.sameValue(done,true);assert.sameValue(value,undefined);}).then($DONE,$DONE);}).catch($DONE); assert.sameValue(callCount,1);"
theorem wrong_identity : verdict src_wrong_identity = some (false,"assertion") := by kernel_rfl

private def src_wrong_count := "var calls=0; var reason={}; var obj={[Symbol.iterator](){throw reason;},get [Symbol.asyncIterator](){calls+=1;return null;}}; var callCount=0; async function* gen(){callCount+=1;yield* obj;throw new Test262Error('past');} var iter=gen(); iter.next().then(()=>{throw new Test262Error('fulfilled');},v=>{assert.sameValue(v,reason);assert.sameValue(calls,0);iter.next().then(({done,value})=>{assert.sameValue(done,true);assert.sameValue(value,undefined);}).then($DONE,$DONE);}).catch($DONE); assert.sameValue(callCount,1);"
theorem wrong_count : verdict src_wrong_count = some (false,"assertion") := by kernel_rfl

private def src_wrong_sync := "var obj={[Symbol.iterator]:7}; var callCount=0; async function* gen(){callCount+=1;yield* obj;throw new Test262Error('past');} var iter=gen(); iter.next().then(()=>{throw new Test262Error('fulfilled');},v=>{assert.sameValue(v.constructor,TypeError);iter.next().then(({done,value})=>{assert.sameValue(done,true);assert.sameValue(value,undefined);}).then($DONE,$DONE);}).catch($DONE); assert.sameValue(callCount,2);"
theorem wrong_sync : verdict src_wrong_sync = some (false,"synchronous") := by kernel_rfl

private def src_wrong_result := "var reason={}; var obj={ [Symbol.asyncIterator](){return {next(){return {then:null,value:7,done:false};}};}}; var callCount=0; async function* gen(){callCount+=1;yield* obj;throw new Test262Error('past');} var iter=gen(); iter.next().then(({value,done})=>{assert.sameValue(value,8);assert.sameValue(done,false);}).then($DONE,$DONE); assert.sameValue(callCount,1);"
theorem wrong_result : verdict src_wrong_result = some (false,"assertion") := by kernel_rfl

private def src_unexpected_yield := "var reason={}; var obj={ [Symbol.asyncIterator](){return {next(){return {then:null,value:7,done:false};}};}}; var callCount=0; async function* gen(){callCount+=1;yield* obj;throw new Test262Error('past');} var iter=gen(); iter.next().then(()=>{throw new Test262Error('fulfilled');},v=>{assert.sameValue(v.constructor,TypeError);iter.next().then(({done,value})=>{assert.sameValue(done,true);assert.sameValue(value,undefined);}).then($DONE,$DONE);}).catch($DONE); assert.sameValue(callCount,1);"
theorem unexpected_yield : verdict src_unexpected_yield = some (false,"assertion") := by kernel_rfl

private def src_unexpected_reject := "var obj={[Symbol.iterator]:7}; var callCount=0; async function* gen(){callCount+=1;yield* obj;throw new Test262Error('past');} var iter=gen(); iter.next().then(({value,done})=>{assert.sameValue(value,8);assert.sameValue(done,false);}).then($DONE,$DONE); assert.sameValue(callCount,1);"
theorem unexpected_reject : verdict src_unexpected_reject = some (false,"TypeError") := by kernel_rfl

private def src_unexpected_reason := "var reason={}; var obj={ [Symbol.asyncIterator](){return {next(){return {then(){throw reason;}};}};}}; var callCount=0; async function* gen(){callCount+=1;yield* obj;throw new Test262Error('past');} var iter=gen(); iter.next().then(({value,done})=>{assert.sameValue(value,7);assert.sameValue(done,false);}).then($DONE,$DONE); assert.sameValue(callCount,1);"
theorem unexpected_reason : verdict src_unexpected_reason = some (false,"reason") := by kernel_rfl

private def src_shadowed := "var Symbol={};var reason={}; var obj={ [Symbol.asyncIterator](){return {next(){return {then:null,value:7,done:false};}};}}; var callCount=0; async function* gen(){callCount+=1;yield* obj;throw new Test262Error('past');} var iter=gen(); iter.next().then(({value,done})=>{assert.sameValue(value,7);assert.sameValue(done,false);}).then($DONE,$DONE); assert.sameValue(callCount,1);"
theorem shadowed : readSource src_shadowed = none := by kernel_rfl

private def src_unread_suffix := "var reason={}; var obj={ [Symbol.asyncIterator](){return {next(){return {then:null,value:7,done:false};}};}}; var callCount=0; async function* gen(){callCount+=1;yield* obj;throw new Test262Error('past');} var iter=gen(); iter.next().then(({value,done})=>{assert.sameValue(value,7);assert.sameValue(done,false);}).then($DONE,$DONE); assert.sameValue(callCount,1); $DONE();"
theorem unread_suffix : readSource src_unread_suffix = none := by kernel_rfl

private def src_double_done := "var obj={[Symbol.iterator]:7}; var callCount=0; async function* gen(){callCount+=1;yield* obj;throw new Test262Error('past');} var iter=gen(); iter.next().then(()=>{throw new Test262Error('fulfilled');},v=>{assert.sameValue(v.constructor,TypeError);$DONE();iter.next().then(({done,value})=>{assert.sameValue(done,true);assert.sameValue(value,undefined);}).then($DONE,$DONE);}).catch($DONE); assert.sameValue(callCount,1);"
theorem double_done : readSource src_double_done = none := by kernel_rfl

private def src_unbound_reason := " var obj={ [Symbol.asyncIterator](){return {next(){return {then(){throw reason;}};}};}}; var callCount=0; async function* gen(){callCount+=1;yield* obj;throw new Test262Error('past');} var iter=gen(); iter.next().then(()=>{throw new Test262Error('fulfilled');},v=>{assert.sameValue(v,reason);iter.next().then(({done,value})=>{assert.sameValue(done,true);assert.sameValue(value,undefined);}).then($DONE,$DONE);}).catch($DONE); assert.sameValue(callCount,1);"
theorem unbound_reason : readSource src_unbound_reason = none := by kernel_rfl

private def src_unbound_calls := " var reason={}; var obj={[Symbol.iterator](){throw reason;},get [Symbol.asyncIterator](){calls+=1;return null;}}; var callCount=0; async function* gen(){callCount+=1;yield* obj;throw new Test262Error('past');} var iter=gen(); iter.next().then(()=>{throw new Test262Error('fulfilled');},v=>{assert.sameValue(v,reason);assert.sameValue(calls,1);iter.next().then(({done,value})=>{assert.sameValue(done,true);assert.sameValue(value,undefined);}).then($DONE,$DONE);}).catch($DONE); assert.sameValue(callCount,1);"
theorem unbound_calls : readSource src_unbound_calls = none := by kernel_rfl

private def src_missing_second := "var obj={[Symbol.iterator]:7}; var callCount=0; async function* gen(){callCount+=1;yield* obj;throw new Test262Error('past');} var iter=gen(); iter.next().then(()=>{throw new Test262Error('fulfilled');},v=>{assert.sameValue(v.constructor,TypeError);}).catch($DONE); assert.sameValue(callCount,1);"
theorem missing_second : readSource src_missing_second = none := by kernel_rfl

private def src_incorrect_callback := "var obj={[Symbol.iterator]:7}; var callCount=0; async function* gen(){callCount+=1;yield* obj;throw new Test262Error('past');} var iter=gen(); iter.next().then(()=>{throw new Test262Error('fulfilled');},v=>{assert.sameValue(v.constructor,TypeError);iter.next().then(({done,value})=>{assert.sameValue(done,true);assert.sameValue(value,undefined);}).then($DONE,undefined);}).catch($DONE); assert.sameValue(callCount,1);"
theorem incorrect_callback : readSource src_incorrect_callback = none := by kernel_rfl

private def src_unsafe_expected := "var reason={}; var obj={ [Symbol.asyncIterator](){return {next(){return {then:null,value:7,done:false};}};}}; var callCount=0; async function* gen(){callCount+=1;yield* obj;throw new Test262Error('past');} var iter=gen(); iter.next().then(({value,done})=>{assert.sameValue(value,9007199254740992);assert.sameValue(done,false);}).then($DONE,$DONE); assert.sameValue(callCount,1);"
theorem unsafe_expected : readSource src_unsafe_expected = none := by kernel_rfl

private def src_bare_symbol := "var reason={}; var obj={ [Symbol.asyncIterator](){return {next(){return Symbol('x');}};}}; var callCount=0; async function* gen(){callCount+=1;yield* obj;throw new Test262Error('past');} var iter=gen(); iter.next().then(()=>{throw new Test262Error('fulfilled');},v=>{assert.sameValue(v.constructor,TypeError);iter.next().then(({done,value})=>{assert.sameValue(done,true);assert.sameValue(value,undefined);}).then($DONE,$DONE);}).catch($DONE); assert.sameValue(callCount,1);"
theorem bare_symbol : readSource src_bare_symbol = none := by kernel_rfl

private def src_yield_line := "var reason={}; var obj={ [Symbol.asyncIterator](){return {next(){return {then:null,value:7,done:false};}};}}; var callCount=0; async function* gen(){callCount+=1;yield/*\n*/* obj;throw new Test262Error('past');} var iter=gen(); iter.next().then(({value,done})=>{assert.sameValue(value,7);assert.sameValue(done,false);}).then($DONE,$DONE); assert.sameValue(callCount,1);"
theorem yield_line : readSource src_yield_line = none := by kernel_rfl

private def src_async_line := "var reason={}; var obj={ [Symbol.asyncIterator](){return {next(){return {then:null,value:7,done:false};}};}}; var callCount=0; async\nfunction* gen(){callCount+=1;yield* obj;throw new Test262Error('past');} var iter=gen(); iter.next().then(({value,done})=>{assert.sameValue(value,7);assert.sameValue(done,false);}).then($DONE,$DONE); assert.sameValue(callCount,1);"
theorem async_line : readSource src_async_line = none := by kernel_rfl

private def src_throw_line := "var reason={}; var obj={ [Symbol.asyncIterator](){return {next(){return {then(){throw\nreason;}};}};}}; var callCount=0; async function* gen(){callCount+=1;yield* obj;throw new Test262Error('past');} var iter=gen(); iter.next().then(()=>{throw new Test262Error('fulfilled');},v=>{assert.sameValue(v,reason);iter.next().then(({done,value})=>{assert.sameValue(done,true);assert.sameValue(value,undefined);}).then($DONE,$DONE);}).catch($DONE); assert.sameValue(callCount,1);"
theorem throw_line : readSource src_throw_line = none := by kernel_rfl

private def src_return_line := "var reason={}; var obj={ [Symbol.asyncIterator](){return {next(){return\n{then:null,value:7,done:false};}};}}; var callCount=0; async function* gen(){callCount+=1;yield* obj;throw new Test262Error('past');} var iter=gen(); iter.next().then(({value,done})=>{assert.sameValue(value,7);assert.sameValue(done,false);}).then($DONE,$DONE); assert.sameValue(callCount,1);"
theorem return_line : readSource src_return_line = none := by kernel_rfl

private def src_arrow_line := "var reason={}; var obj={ [Symbol.asyncIterator](){return {next(){return {then:null,value:7,done:false};}};}}; var callCount=0; async function* gen(){callCount+=1;yield* obj;throw new Test262Error('past');} var iter=gen(); iter.next().then(({value,done})\n=>{assert.sameValue(value,7);assert.sameValue(done,false);}).then($DONE,$DONE); assert.sameValue(callCount,1);"
theorem arrow_line : readSource src_arrow_line = none := by kernel_rfl

private def src_bad_static := "var obj={[Symbol.iterator]:1};var callCount=0;var C=class{async *gen(){callCount+=1;yield* obj;throw new Test262Error('x');}} var gen=C.prototype.gen;var iter=gen();iter.next().then(()=>{throw new Test262Error('fulfilled');},v=>{assert.sameValue(v.constructor,TypeError);iter.next().then(({done,value})=>{assert.sameValue(done,true);assert.sameValue(value,undefined);}).then($DONE,$DONE);}).catch($DONE); assert.sameValue(callCount,1);"
theorem bad_static : readSource src_bad_static = none := by kernel_rfl

private def src_bad_then := "var reason={}; var obj={ [Symbol.asyncIterator](){return {next(){return {then(resolve){resolve(1);}};}};}}; var callCount=0; async function* gen(){callCount+=1;yield* obj;throw new Test262Error('past');} var iter=gen(); iter.next().then(()=>{throw new Test262Error('fulfilled');},v=>{assert.sameValue(v.constructor,TypeError);iter.next().then(({done,value})=>{assert.sameValue(done,true);assert.sameValue(value,undefined);}).then($DONE,$DONE);}).catch($DONE); assert.sameValue(callCount,1);"
theorem bad_then : readSource src_bad_then = none := by kernel_rfl

private def src_sync_unmodeled := "var obj={[Symbol.iterator](){return {next(){return 5;}};}};var callCount=0; async function* gen(){callCount+=1;yield* obj;throw new Test262Error('past');} var iter=gen(); iter.next().then(()=>{throw new Test262Error('fulfilled');},v=>{assert.sameValue(v.constructor,TypeError);iter.next().then(({done,value})=>{assert.sameValue(done,true);assert.sameValue(value,undefined);}).then($DONE,$DONE);}).catch($DONE); assert.sameValue(callCount,1);"
theorem sync_unmodeled : readSource src_sync_unmodeled = none := by kernel_rfl

private def src_unsupported_body := "var reason={}; var obj={ [Symbol.asyncIterator](){return {next(){return {then:null,value:7,done:false};}};}}; var callCount=0; async function* gen(){callCount+=1;yield obj;throw new Test262Error('past');} var iter=gen(); iter.next().then(({value,done})=>{assert.sameValue(value,7);assert.sameValue(done,false);}).then($DONE,$DONE); assert.sameValue(callCount,1);"
theorem unsupported_body : readSource src_unsupported_body = none := by kernel_rfl

private def src_unsupported_await := "var reason={}; var obj={ [Symbol.asyncIterator](){return {next(){return {then:null,value:7,done:false};}};}}; var callCount=0; async function* gen(){callCount+=1;await obj;throw new Test262Error('past');} var iter=gen(); iter.next().then(({value,done})=>{assert.sameValue(value,7);assert.sameValue(done,false);}).then($DONE,$DONE); assert.sameValue(callCount,1);"
theorem unsupported_await : readSource src_unsupported_await = none := by kernel_rfl

private def src_additional_next := "var obj={[Symbol.iterator]:7}; var callCount=0; async function* gen(){callCount+=1;yield* obj;throw new Test262Error('past');} var iter=gen(); iter.next(2).then(()=>{throw new Test262Error('fulfilled');},v=>{assert.sameValue(v.constructor,TypeError);iter.next().then(({done,value})=>{assert.sameValue(done,true);assert.sameValue(value,undefined);}).then($DONE,$DONE);}).catch($DONE); assert.sameValue(callCount,1);"
theorem additional_next : readSource src_additional_next = none := by kernel_rfl

theorem no_reordering {s t : Machine} {j : Job} {ops : List Command}
    (ineligible : s.tasks.queue.head? ≠ some j) :
    step s ⟨.reaction j,ops⟩ ≠ some t := by
  intro got
  cases step_iff.mp got with
  | reaction _ queue _ =>
    apply ineligible
    rw [queue]; rfl

theorem no_host_jump {s t : Machine} {fn : Nat} {ops : List Command}
    (busy : s.tasks.queue ≠ []) : step s ⟨.host fn,ops⟩ ≠ some t := by
  intro got
  cases step_iff.mp got with
  | host _ queue _ => exact busy queue

theorem wrong_host {s t : Machine} {fn : Nat} {ops : List Command}
    (wrong : s.host ≠ some fn) : step s ⟨.host fn,ops⟩ ≠ some t := by
  intro got
  cases step_iff.mp got with
  | host wait _ _ => exact wrong wait

theorem no_stale_execution (f : Frame) (ended : f.status = .completed) :
    enter f = none := by
  unfold enter
  rw [ended]
  rfl

end JsProof.Test262.AsyncDelegate.Tests

#print axioms JsProof.Test262.AsyncDelegate.Tokens
#print axioms JsProof.Test262.AsyncDelegate.lexAll
#print axioms JsProof.Test262.AsyncDelegate.Reader
#print axioms JsProof.Test262.AsyncDelegate.Atom
#print axioms JsProof.Test262.AsyncDelegate.Body
#print axioms JsProof.Test262.AsyncDelegate.Member
#print axioms JsProof.Test262.AsyncDelegate.Fields
#print axioms JsProof.Test262.AsyncDelegate.Setup
#print axioms JsProof.Test262.AsyncDelegate.Form
#print axioms JsProof.Test262.AsyncDelegate.Expected
#print axioms JsProof.Test262.AsyncDelegate.Observer
#print axioms JsProof.Test262.AsyncDelegate.Program
#print axioms JsProof.Test262.AsyncDelegate.atom
#print axioms JsProof.Test262.AsyncDelegate.raiseReason
#print axioms JsProof.Test262.AsyncDelegate.raiseTest
#print axioms JsProof.Test262.AsyncDelegate.returning
#print axioms JsProof.Test262.AsyncDelegate.arrow
#print axioms JsProof.Test262.AsyncDelegate.message
#print axioms JsProof.Test262.AsyncDelegate.throw_newline
#print axioms JsProof.Test262.AsyncDelegate.return_newline
#print axioms JsProof.Test262.AsyncDelegate.throwingMethod
#print axioms JsProof.Test262.AsyncDelegate.resultFields
#print axioms JsProof.Test262.AsyncDelegate.nextFields
#print axioms JsProof.Test262.AsyncDelegate.sourceGetter
#print axioms JsProof.Test262.AsyncDelegate.member
#print axioms JsProof.Test262.AsyncDelegate.numberTrap
#print axioms JsProof.Test262.AsyncDelegate.setup
#print axioms JsProof.Test262.AsyncDelegate.generatorBody
#print axioms JsProof.Test262.AsyncDelegate.iter
#print axioms JsProof.Test262.AsyncDelegate.own
#print axioms JsProof.Test262.AsyncDelegate.privateChecks
#print axioms JsProof.Test262.AsyncDelegate.privateGetter
#print axioms JsProof.Test262.AsyncDelegate.statementEnd
#print axioms JsProof.Test262.AsyncDelegate.classForm
#print axioms JsProof.Test262.AsyncDelegate.expressionForm
#print axioms JsProof.Test262.AsyncDelegate.declaration
#print axioms JsProof.Test262.AsyncDelegate.generator
#print axioms JsProof.Test262.AsyncDelegate.assertAt
#print axioms JsProof.Test262.AsyncDelegate.numberCheck
#print axioms JsProof.Test262.AsyncDelegate.asserted
#print axioms JsProof.Test262.AsyncDelegate.reportTail
#print axioms JsProof.Test262.AsyncDelegate.afterError
#print axioms JsProof.Test262.AsyncDelegate.rejectHandler
#print axioms JsProof.Test262.AsyncDelegate.observe
#print axioms JsProof.Test262.AsyncDelegate.afterCount
#print axioms JsProof.Test262.AsyncDelegate.parse
#print axioms JsProof.Test262.AsyncDelegate.genKey
#print axioms JsProof.Test262.AsyncDelegate.privateKey
#print axioms JsProof.Test262.AsyncDelegate.prototypeKey
#print axioms JsProof.Test262.AsyncDelegate.methodKey
#print axioms JsProof.Test262.AsyncDelegate.generatorDescriptor
#print axioms JsProof.Test262.AsyncDelegate.classHeap
#print axioms JsProof.Test262.AsyncDelegate.brand
#print axioms JsProof.Test262.AsyncDelegate.installClass
#print axioms JsProof.Test262.AsyncDelegate.forwardPrivate
#print axioms JsProof.Test262.AsyncDelegate.readObject
#print axioms JsProof.Test262.AsyncDelegate.noPublicKey
#print axioms JsProof.Test262.AsyncDelegate.Selection
#print axioms JsProof.Test262.AsyncDelegate.selectClass
#print axioms JsProof.Test262.AsyncDelegate.select
#print axioms JsProof.Test262.AsyncDelegate.Form.selection
#print axioms JsProof.Test262.AsyncDelegate.selected
#print axioms JsProof.Test262.AsyncDelegate.private_installed
#print axioms JsProof.Test262.AsyncDelegate.wrong_brand
#print axioms JsProof.Test262.AsyncDelegate.right_brand
#print axioms JsProof.Test262.AsyncDelegate.generator_receiver
#print axioms JsProof.Test262.AsyncDelegate.Site
#print axioms JsProof.Test262.AsyncDelegate.Site.fn
#print axioms JsProof.Test262.AsyncDelegate.siteAt
#print axioms JsProof.Test262.AsyncDelegate.site_roundtrip
#print axioms JsProof.Test262.AsyncDelegate.Site.owner
#print axioms JsProof.Test262.AsyncDelegate.Site.key
#print axioms JsProof.Test262.AsyncDelegate.Setup.member
#print axioms JsProof.Test262.AsyncDelegate.Atom.literal
#print axioms JsProof.Test262.AsyncDelegate.Member.field
#print axioms JsProof.Test262.AsyncDelegate.record
#print axioms JsProof.Test262.AsyncDelegate.Effect
#print axioms JsProof.Test262.AsyncDelegate.Journal
#print axioms JsProof.Test262.AsyncDelegate.Store
#print axioms JsProof.Test262.AsyncDelegate.Reply
#print axioms JsProof.Test262.AsyncDelegate.resultOrder
#print axioms JsProof.Test262.AsyncDelegate.initial
#print axioms JsProof.Test262.AsyncDelegate.note
#print axioms JsProof.Test262.AsyncDelegate.counted
#print axioms JsProof.Test262.AsyncDelegate.invoke
#print axioms JsProof.Test262.AsyncDelegate.call
#print axioms JsProof.Test262.AsyncDelegate.read
#print axioms JsProof.Test262.AsyncDelegate.applyValue
#print axioms JsProof.Test262.AsyncDelegate.method_body
#print axioms JsProof.Test262.AsyncDelegate.getter_body
#print axioms JsProof.Test262.AsyncDelegate.non_callable
#print axioms JsProof.Test262.AsyncDelegate.missing
#print axioms JsProof.Test262.AsyncDelegate.callReply
#print axioms JsProof.Test262.AsyncDelegate.takeNext
#print axioms JsProof.Test262.AsyncDelegate.iteratorResult
#print axioms JsProof.Test262.AsyncDelegate.fromMethod
#print axioms JsProof.Test262.AsyncDelegate.fallback
#print axioms JsProof.Test262.AsyncDelegate.acquire
#print axioms JsProof.Test262.AsyncDelegate.uses_sync
#print axioms JsProof.Test262.AsyncDelegate.uses_async
#print axioms JsProof.Test262.AsyncDelegate.acquisition_throws
#print axioms JsProof.Test262.AsyncDelegate.acquisition_type
#print axioms JsProof.Test262.AsyncDelegate.next_lookup_throws
#print axioms JsProof.Test262.AsyncDelegate.first_argument
#print axioms JsProof.Test262.AsyncDelegate.next_not_callable
#print axioms JsProof.Test262.AsyncDelegate.Fault
#print axioms JsProof.Test262.AsyncDelegate.Fault.error
#print axioms JsProof.Test262.AsyncDelegate.fault
#print axioms JsProof.Test262.AsyncDelegate.Ready
#print axioms JsProof.Test262.AsyncDelegate.Ready.outcome
#print axioms JsProof.Test262.AsyncDelegate.Ready.supported
#print axioms JsProof.Test262.AsyncDelegate.Motion
#print axioms JsProof.Test262.AsyncDelegate.callable
#print axioms JsProof.Test262.AsyncDelegate.resolveThen
#print axioms JsProof.Test262.AsyncDelegate.prepare
#print axioms JsProof.Test262.AsyncDelegate.start
#print axioms JsProof.Test262.AsyncDelegate.thenJob
#print axioms JsProof.Test262.AsyncDelegate.Answer
#print axioms JsProof.Test262.AsyncDelegate.Answer.outcome
#print axioms JsProof.Test262.AsyncDelegate.Answer.supported
#print axioms JsProof.Test262.AsyncDelegate.inspectValue
#print axioms JsProof.Test262.AsyncDelegate.inspectResult
#print axioms JsProof.Test262.AsyncDelegate.resume
#print axioms JsProof.Test262.AsyncDelegate.primitive_ignores_then
#print axioms JsProof.Test262.AsyncDelegate.then_getter_throws
#print axioms JsProof.Test262.AsyncDelegate.then_method
#print axioms JsProof.Test262.AsyncDelegate.then_data
#print axioms JsProof.Test262.AsyncDelegate.done_throws
#print axioms JsProof.Test262.AsyncDelegate.value_throws
#print axioms JsProof.Test262.AsyncDelegate.Status
#print axioms JsProof.Test262.AsyncDelegate.Answer.status
#print axioms JsProof.Test262.AsyncDelegate.Frame
#print axioms JsProof.Test262.AsyncDelegate.enter
#print axioms JsProof.Test262.AsyncDelegate.recheck
#print axioms JsProof.Test262.AsyncDelegate.checked_again
#print axioms JsProof.Test262.AsyncDelegate.Origin
#print axioms JsProof.Test262.AsyncDelegate.activate
#print axioms JsProof.Test262.AsyncDelegate.activation
#print axioms JsProof.Test262.AsyncDelegate.Delay
#print axioms JsProof.Test262.AsyncDelegate.Process
#print axioms JsProof.Test262.AsyncDelegate.advance
#print axioms JsProof.Test262.AsyncDelegate.Advanced
#print axioms JsProof.Test262.AsyncDelegate.advanced_iff
#print axioms JsProof.Test262.AsyncDelegate.deferred_failure
#print axioms JsProof.Test262.AsyncDelegate.Cell
#print axioms JsProof.Test262.AsyncDelegate.completeCell
#print axioms JsProof.Test262.AsyncDelegate.nextCompleted
#print axioms JsProof.Test262.AsyncDelegate.completed_again
#print axioms JsProof.Test262.AsyncDelegate.Assertion
#print axioms JsProof.Test262.AsyncDelegate.Assertion.holds
#print axioms JsProof.Test262.AsyncDelegate.rejection
#print axioms JsProof.Test262.AsyncDelegate.fulfillment
#print axioms JsProof.Test262.AsyncDelegate.secondChecks
#print axioms JsProof.Test262.AsyncDelegate.Route
#print axioms JsProof.Test262.AsyncDelegate.rejectedAssertion
#print axioms JsProof.Test262.AsyncDelegate.Route.output
#print axioms JsProof.Test262.AsyncDelegate.Route.notification
#print axioms JsProof.Test262.AsyncDelegate.Client
#print axioms JsProof.Test262.AsyncDelegate.observeRequest
#print axioms JsProof.Test262.AsyncDelegate.statusAfter
#print axioms JsProof.Test262.AsyncDelegate.client
#print axioms JsProof.Test262.AsyncDelegate.syncCheck
#print axioms JsProof.Test262.AsyncDelegate.Good
#print axioms JsProof.Test262.AsyncDelegate.Matches
#print axioms JsProof.Test262.AsyncDelegate.only_success
#print axioms JsProof.Test262.AsyncDelegate.second_unchanged
#print axioms JsProof.Test262.AsyncDelegate.Expected.error
#print axioms JsProof.Test262.AsyncDelegate.CountMatches
#print axioms JsProof.Test262.AsyncDelegate.rejection_iff
#print axioms JsProof.Test262.AsyncDelegate.fulfillment_iff
#print axioms JsProof.Test262.AsyncDelegate.decision
#print axioms JsProof.Test262.AsyncDelegate.client_result
#print axioms JsProof.Test262.AsyncDelegate.decision_iff
#print axioms JsProof.Test262.AsyncDelegate.client_accepts
#print axioms JsProof.Test262.AsyncDelegate.Tag
#print axioms JsProof.Test262.AsyncDelegate.Job
#print axioms JsProof.Test262.AsyncDelegate.Tasks
#print axioms JsProof.Test262.AsyncDelegate.Command
#print axioms JsProof.Test262.AsyncDelegate.Turn
#print axioms JsProof.Test262.AsyncDelegate.Step
#print axioms JsProof.Test262.AsyncDelegate.Machine
#print axioms JsProof.Test262.AsyncDelegate.Step.job
#print axioms JsProof.Test262.AsyncDelegate.takeTurn
#print axioms JsProof.Test262.AsyncDelegate.step
#print axioms JsProof.Test262.AsyncDelegate.execute
#print axioms JsProof.Test262.AsyncDelegate.Moves
#print axioms JsProof.Test262.AsyncDelegate.Runs
#print axioms JsProof.Test262.AsyncDelegate.step_iff
#print axioms JsProof.Test262.AsyncDelegate.execute_iff
#print axioms JsProof.Test262.AsyncDelegate.Runs.fifo
#print axioms JsProof.Test262.AsyncDelegate.Delay.base
#print axioms JsProof.Test262.AsyncDelegate.Delay.host
#print axioms JsProof.Test262.AsyncDelegate.Observer.tail
#print axioms JsProof.Test262.AsyncDelegate.openRequest
#print axioms JsProof.Test262.AsyncDelegate.register
#print axioms JsProof.Test262.AsyncDelegate.launch
#print axioms JsProof.Test262.AsyncDelegate.wake
#print axioms JsProof.Test262.AsyncDelegate.Delay.steps
#print axioms JsProof.Test262.AsyncDelegate.secondOutcome
#print axioms JsProof.Test262.AsyncDelegate.respond
#print axioms JsProof.Test262.AsyncDelegate.schedule
#print axioms JsProof.Test262.AsyncDelegate.Step.notification
#print axioms JsProof.Test262.AsyncDelegate.one_report
#print axioms JsProof.Test262.AsyncDelegate.Route.handler
#print axioms JsProof.Test262.AsyncDelegate.client_handler
#print axioms JsProof.Test262.AsyncDelegate.clean
#print axioms JsProof.Test262.AsyncDelegate.Log
#print axioms JsProof.Test262.AsyncDelegate.waiting
#print axioms JsProof.Test262.AsyncDelegate.arrivals
#print axioms JsProof.Test262.AsyncDelegate.readyClient
#print axioms JsProof.Test262.AsyncDelegate.arrival
#print axioms JsProof.Test262.AsyncDelegate.arrival_lookup
#print axioms JsProof.Test262.AsyncDelegate.Runs.join
#print axioms JsProof.Test262.AsyncDelegate.Stored
#print axioms JsProof.Test262.AsyncDelegate.Stored.all
#print axioms JsProof.Test262.AsyncDelegate.Delay.answers
#print axioms JsProof.Test262.AsyncDelegate.receipts
#print axioms JsProof.Test262.AsyncDelegate.Finished
#print axioms JsProof.Test262.AsyncDelegate.response
#print axioms JsProof.Test262.AsyncDelegate.schedule_total
#print axioms JsProof.Test262.AsyncDelegate.schedule_unique
#print axioms JsProof.Test262.AsyncDelegate.Process.timeline
#print axioms JsProof.Test262.AsyncDelegate.Process.opening
#print axioms JsProof.Test262.AsyncDelegate.Process.accept
#print axioms JsProof.Test262.AsyncDelegate.Program.check
#print axioms JsProof.Test262.AsyncDelegate.Execution
#print axioms JsProof.Test262.AsyncDelegate.Program.Passes
#print axioms JsProof.Test262.AsyncDelegate.Program.check_iff
#print axioms JsProof.Test262.AsyncDelegate.Execution.finished
#print axioms JsProof.Test262.AsyncDelegate.Execution.matched
#print axioms JsProof.Test262.AsyncDelegate.operational_iff
#print axioms JsProof.Test262.AsyncDelegate.fails_iff
#print axioms JsProof.Test262.AsyncDelegate.increment
#print axioms JsProof.Test262.AsyncDelegate.updates
#print axioms JsProof.Test262.AsyncDelegate.updates_append
#print axioms JsProof.Test262.AsyncDelegate.Changes
#print axioms JsProof.Test262.AsyncDelegate.Changes.refl
#print axioms JsProof.Test262.AsyncDelegate.Changes.trans
#print axioms JsProof.Test262.AsyncDelegate.Changes.whole
#print axioms JsProof.Test262.AsyncDelegate.Traced
#print axioms JsProof.Test262.AsyncDelegate.Changes.before
#print axioms JsProof.Test262.AsyncDelegate.Traced.after
#print axioms JsProof.Test262.AsyncDelegate.invoke_changes
#print axioms JsProof.Test262.AsyncDelegate.call_changes
#print axioms JsProof.Test262.AsyncDelegate.descriptor_changes
#print axioms JsProof.Test262.AsyncDelegate.read_changes
#print axioms JsProof.Test262.AsyncDelegate.reply_changes
#print axioms JsProof.Test262.AsyncDelegate.next_changes
#print axioms JsProof.Test262.AsyncDelegate.result_changes
#print axioms JsProof.Test262.AsyncDelegate.method_changes
#print axioms JsProof.Test262.AsyncDelegate.fallback_changes
#print axioms JsProof.Test262.AsyncDelegate.acquire_changes
#print axioms JsProof.Test262.AsyncDelegate.then_changes
#print axioms JsProof.Test262.AsyncDelegate.prepare_changes
#print axioms JsProof.Test262.AsyncDelegate.start_changes
#print axioms JsProof.Test262.AsyncDelegate.host_changes
#print axioms JsProof.Test262.AsyncDelegate.value_changes
#print axioms JsProof.Test262.AsyncDelegate.inspect_changes
#print axioms JsProof.Test262.AsyncDelegate.resume_changes
#print axioms JsProof.Test262.AsyncDelegate.Advanced.after_start
#print axioms JsProof.Test262.AsyncDelegate.Retained
#print axioms JsProof.Test262.AsyncDelegate.Advanced.retained
#print axioms JsProof.Test262.AsyncDelegate.Observed
#print axioms JsProof.Test262.AsyncDelegate.Execution.observations
#print axioms JsProof.Test262.AsyncDelegate.Post
#print axioms JsProof.Test262.AsyncDelegate.effects
#print axioms JsProof.Test262.AsyncDelegate.Pass
#print axioms JsProof.Test262.AsyncDelegate.pass
#print axioms JsProof.Test262.AsyncDelegate.Pass.effects
#print axioms JsProof.Test262.AsyncDelegate.Tests.yield_ok
#print axioms JsProof.Test262.AsyncDelegate.Tests.then_throws
#print axioms JsProof.Test262.AsyncDelegate.Tests.getter_throws
#print axioms JsProof.Test262.AsyncDelegate.Tests.sync_closed
#print axioms JsProof.Test262.AsyncDelegate.Tests.getter_count
#print axioms JsProof.Test262.AsyncDelegate.Tests.safe_limit
#print axioms JsProof.Test262.AsyncDelegate.Tests.poison_unused
#print axioms JsProof.Test262.AsyncDelegate.Tests.wrong_type
#print axioms JsProof.Test262.AsyncDelegate.Tests.wrong_identity
#print axioms JsProof.Test262.AsyncDelegate.Tests.wrong_count
#print axioms JsProof.Test262.AsyncDelegate.Tests.wrong_sync
#print axioms JsProof.Test262.AsyncDelegate.Tests.wrong_result
#print axioms JsProof.Test262.AsyncDelegate.Tests.unexpected_yield
#print axioms JsProof.Test262.AsyncDelegate.Tests.unexpected_reject
#print axioms JsProof.Test262.AsyncDelegate.Tests.unexpected_reason
#print axioms JsProof.Test262.AsyncDelegate.Tests.shadowed
#print axioms JsProof.Test262.AsyncDelegate.Tests.unread_suffix
#print axioms JsProof.Test262.AsyncDelegate.Tests.double_done
#print axioms JsProof.Test262.AsyncDelegate.Tests.unbound_reason
#print axioms JsProof.Test262.AsyncDelegate.Tests.unbound_calls
#print axioms JsProof.Test262.AsyncDelegate.Tests.missing_second
#print axioms JsProof.Test262.AsyncDelegate.Tests.incorrect_callback
#print axioms JsProof.Test262.AsyncDelegate.Tests.unsafe_expected
#print axioms JsProof.Test262.AsyncDelegate.Tests.bare_symbol
#print axioms JsProof.Test262.AsyncDelegate.Tests.yield_line
#print axioms JsProof.Test262.AsyncDelegate.Tests.async_line
#print axioms JsProof.Test262.AsyncDelegate.Tests.throw_line
#print axioms JsProof.Test262.AsyncDelegate.Tests.return_line
#print axioms JsProof.Test262.AsyncDelegate.Tests.arrow_line
#print axioms JsProof.Test262.AsyncDelegate.Tests.bad_static
#print axioms JsProof.Test262.AsyncDelegate.Tests.bad_then
#print axioms JsProof.Test262.AsyncDelegate.Tests.sync_unmodeled
#print axioms JsProof.Test262.AsyncDelegate.Tests.unsupported_body
#print axioms JsProof.Test262.AsyncDelegate.Tests.unsupported_await
#print axioms JsProof.Test262.AsyncDelegate.Tests.additional_next
#print axioms JsProof.Test262.AsyncDelegate.Tests.no_reordering
#print axioms JsProof.Test262.AsyncDelegate.Tests.no_host_jump
#print axioms JsProof.Test262.AsyncDelegate.Tests.wrong_host
#print axioms JsProof.Test262.AsyncDelegate.Tests.no_stale_execution
