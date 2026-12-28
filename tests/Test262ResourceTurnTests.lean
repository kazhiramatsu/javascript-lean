import Test262Reflexivity
import Test262ResourceTurn

set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ResourceTurn.Controls

def accepts (src : String) : Bool :=
  match lexAll src with
  | .ok tokens => (parse tokens).any check
  | .error _ => false

theorem short : accepts
    "asyncTest(async function(){var stack=new AsyncDisposableStack();stack.use(null);await stack.disposeAsync();});" = true := by kernel_rfl

theorem bad_value : accepts
    "asyncTest(async function(){var stack=new AsyncDisposableStack();stack.use(false);await stack.disposeAsync();});" = false := by kernel_rfl

theorem no_await : accepts
    "asyncTest(async function(){var stack=new AsyncDisposableStack();stack.use(null);stack.disposeAsync();});" = false := by kernel_rfl

theorem newline : accepts
    "asyncTest(async\nfunction(){var stack=new AsyncDisposableStack();stack.use(null);await stack.disposeAsync();});" = false := by kernel_rfl

theorem settled : accepts
    "asyncTest(async function(){var stack=new AsyncDisposableStack();var p=stack.disposeAsync();var r1=await stack.disposeAsync();var r2=await p;var r3=await stack.disposeAsync();assert.sameValue(r1,undefined);assert.sameValue(r2,undefined);assert.sameValue(r3,undefined);});" = true := by kernel_rfl

theorem wrong_result : accepts
    "asyncTest(async function(){var stack=new AsyncDisposableStack();var p=stack.disposeAsync();var r1=await stack.disposeAsync();var r2=await p;var r3=await stack.disposeAsync();assert.sameValue(r1,undefined);assert.sameValue(r2,undefined);assert.sameValue(r3,null);});" = false := by kernel_rfl

theorem instant : accepts
    "asyncTest(async function(){var stack=new AsyncDisposableStack();var wasDisposed=stack.disposed;var p=stack.disposeAsync();var wasDisposedBeforeAwait=stack.disposed;await p;var isDisposedAfterAwait=stack.disposed;assert.sameValue(wasDisposed,false);assert.sameValue(wasDisposedBeforeAwait,true);assert.sameValue(isDisposedAfterAwait,true);});" = true := by kernel_rfl

theorem too_late : accepts
    "asyncTest(async function(){var stack=new AsyncDisposableStack();var wasDisposed=stack.disposed;var p=stack.disposeAsync();var wasDisposedBeforeAwait=stack.disposed;await p;var isDisposedAfterAwait=stack.disposed;assert.sameValue(wasDisposed,false);assert.sameValue(wasDisposedBeforeAwait,false);assert.sameValue(isDisposedAfterAwait,true);});" = false := by kernel_rfl

theorem empty : accepts
    "asyncTest(async function(){var stack=new AsyncDisposableStack();var sequence=[];await Promise.all([Promise.resolve().then(()=>{sequence.push('a');}),stack.disposeAsync().then(()=>{sequence.push('z');}),Promise.resolve().then(()=>{sequence.push('c');})]);assert.compareArray(sequence,['a','z','c']);});" = true := by kernel_rfl

theorem aligned : accepts
    "asyncTest(async function(){var stack=new AsyncDisposableStack();var sequence=[];stack.use(null);await Promise.all([Promise.resolve().then(()=>0).then(()=>{sequence.push('a');}),stack.disposeAsync().then(()=>{sequence.push('z');}),Promise.resolve().then(()=>0).then(()=>{sequence.push('c');})]);assert.compareArray(sequence,['a','z','c']);});" = true := by kernel_rfl

theorem undef : accepts
    "asyncTest(async function(){var stack=new AsyncDisposableStack();var sequence=[];stack.use(undefined);await Promise.all([Promise.resolve().then(()=>0).then(()=>{sequence.push('a');}),stack.disposeAsync().then(()=>{sequence.push('z');}),Promise.resolve().then(()=>0).then(()=>{sequence.push('c');})]);assert.compareArray(sequence,['a','z','c']);});" = true := by kernel_rfl

theorem fast : accepts
    "asyncTest(async function(){var stack=new AsyncDisposableStack();var sequence=[];await Promise.all([Promise.resolve().then(()=>0).then(()=>{sequence.push('a');}),stack.disposeAsync().then(()=>{sequence.push('z');}),Promise.resolve().then(()=>0).then(()=>{sequence.push('c');})]);assert.compareArray(sequence,['z','a','c']);});" = true := by kernel_rfl

theorem slow : accepts
    "asyncTest(async function(){var stack=new AsyncDisposableStack();var sequence=[];stack.use(null);await Promise.all([Promise.resolve().then(()=>{sequence.push('a');}),stack.disposeAsync().then(()=>{sequence.push('z');}),Promise.resolve().then(()=>{sequence.push('c');})]);assert.compareArray(sequence,['a','c','z']);});" = true := by kernel_rfl

theorem wrong_slow : accepts
    "asyncTest(async function(){var stack=new AsyncDisposableStack();var sequence=[];stack.use(null);await Promise.all([Promise.resolve().then(()=>{sequence.push('a');}),stack.disposeAsync().then(()=>{sequence.push('z');}),Promise.resolve().then(()=>{sequence.push('c');})]);assert.compareArray(sequence,['a','z','c']);});" = false := by kernel_rfl

theorem wrong_fast : accepts
    "asyncTest(async function(){var stack=new AsyncDisposableStack();var sequence=[];await Promise.all([Promise.resolve().then(()=>0).then(()=>{sequence.push('a');}),stack.disposeAsync().then(()=>{sequence.push('z');}),Promise.resolve().then(()=>0).then(()=>{sequence.push('c');})]);assert.compareArray(sequence,['a','z','c']);});" = false := by kernel_rfl

theorem extra : accepts
    "asyncTest(async function(){var stack=new AsyncDisposableStack();var sequence=[];stack.use(null);await Promise.all([Promise.resolve().then(()=>0).then(()=>{sequence.push('a');}),stack.disposeAsync().then(()=>{sequence.push('z');}),Promise.resolve().then(()=>0).then(()=>{sequence.push('c');})]);assert.compareArray(sequence,['a','z','c']);});unseen();" = false := by kernel_rfl

theorem arrow : accepts
    "asyncTest(async function(){var stack=new AsyncDisposableStack();var sequence=[];await Promise.all([Promise.resolve().then(()\n=>{sequence.push('a');}),stack.disposeAsync().then(()=>{sequence.push('z');}),Promise.resolve().then(()=>{sequence.push('c');})]);assert.compareArray(sequence,['a','z','c']);});" = false := by kernel_rfl

end JsProof.Test262.ResourceTurn.Controls

#print axioms JsProof.Test262.ResourceTurn.pass
#print axioms JsProof.Test262.ResourceTurn.verified
#print axioms JsProof.Test262.ResourceTurn.resumed
#print axioms JsProof.Test262.ResourceTurn.awaited
#print axioms JsProof.Test262.ResourceTurn.before_suspend
#print axioms JsProof.Test262.ResourceTurn.repeated
#print axioms JsProof.Test262.ResourceTurn.prepared
#print axioms JsProof.Test262.ResourceTurn.immediate
#print axioms JsProof.Test262.ResourceTurn.delayed
#print axioms JsProof.Test262.ResourceTurn.initially
#print axioms JsProof.Test262.ResourceTurn.checked_order
#print axioms JsProof.Test262.ResourceTurn.balanced
#print axioms JsProof.Test262.ResourceTurn.extra_turn
#print axioms JsProof.Test262.ResourceTurn.skipped_turn
#print axioms JsProof.Test262.ResourceQueue.installed
#print axioms JsProof.Test262.ResourceQueue.queued
#print axioms JsProof.Test262.ResourceQueue.pending
#print axioms JsProof.Test262.ResourceQueue.step_iff
#print axioms JsProof.Test262.ResourceQueue.drained
#print axioms JsProof.Test262.ResourceTurn.Controls.short
#print axioms JsProof.Test262.ResourceTurn.Controls.bad_value
#print axioms JsProof.Test262.ResourceTurn.Controls.no_await
#print axioms JsProof.Test262.ResourceTurn.Controls.newline
#print axioms JsProof.Test262.ResourceTurn.Controls.settled
#print axioms JsProof.Test262.ResourceTurn.Controls.wrong_result
#print axioms JsProof.Test262.ResourceTurn.Controls.instant
#print axioms JsProof.Test262.ResourceTurn.Controls.too_late
#print axioms JsProof.Test262.ResourceTurn.Controls.empty
#print axioms JsProof.Test262.ResourceTurn.Controls.aligned
#print axioms JsProof.Test262.ResourceTurn.Controls.undef
#print axioms JsProof.Test262.ResourceTurn.Controls.fast
#print axioms JsProof.Test262.ResourceTurn.Controls.slow
#print axioms JsProof.Test262.ResourceTurn.Controls.wrong_slow
#print axioms JsProof.Test262.ResourceTurn.Controls.wrong_fast
#print axioms JsProof.Test262.ResourceTurn.Controls.extra
#print axioms JsProof.Test262.ResourceTurn.Controls.arrow
#print axioms JsProof.Objects.Resources.no_await
#print axioms JsProof.Objects.Resources.skip_nullish
#print axioms JsProof.Objects.Resources.exactly_one
#print axioms JsProof.Objects.Resources.already_waited
#print axioms JsProof.Objects.Resources.direct_throw
#print axioms JsProof.Objects.Resources.resumed
