import Test262AggregateIterPieces
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.AggregateIter.Tests

open JsProof.Values


def inspect (mode : Mode) (s : String) := ((lex s).toOption.bind parse).map (approved mode)

-- ASI may precede the method's closing brace. An inserted break after
-- return does not evaluate the iterator expression.
example : inspect .failures "var case1={[Symbol.iterator](){return {get next(){throw new Test262Error();}}\n}};assert.throws(Test262Error,()=>{var obj=new AggregateError(case1);},\"sample\");" = some true := by kernel_rfl
example : inspect .failures "var case1={[Symbol.iterator](){return {get next(){return {};}}\n}};assert.throws(TypeError,()=>{var obj=new AggregateError(case1);},\"sample\");" = some true := by kernel_rfl
example : inspect .failures "var case1={[Symbol.iterator](){return {next(){throw new Test262Error();}}\n}};assert.throws(Test262Error,()=>{var obj=new AggregateError(case1);},\"sample\");" = some true := by kernel_rfl
example : inspect .failures "var case1={[Symbol.iterator](){return {next(){return undefined;}}\n}};assert.throws(TypeError,()=>{var obj=new AggregateError(case1);},\"sample\");" = some true := by kernel_rfl
example : inspect .failures "var case1={[Symbol.iterator](){return {next(){return 'bad';}}\n}};assert.throws(TypeError,()=>{var obj=new AggregateError(case1);},\"sample\");" = some true := by kernel_rfl
example : inspect .failures "var case1={[Symbol.iterator](){return {next(){return {get done(){throw new Test262Error();}};}}\n}};assert.throws(Test262Error,()=>{var obj=new AggregateError(case1);},\"sample\");" = some true := by kernel_rfl
example : inspect .failures "var case1={[Symbol.iterator](){return\n{get next(){throw new Test262Error();}}\n}};assert.throws(Test262Error,()=>{var obj=new AggregateError(case1);},\"sample\");" = none := by kernel_rfl
example : inspect .failures "var case1={[Symbol.iterator](){return {get next(){throw new Test262Error();}}extra()}};assert.throws(Test262Error,()=>{var obj=new AggregateError(case1);},\"sample\");" = none := by kernel_rfl
example : inspect .failures "var case1={[Symbol.iterator](){return {next(){return 'bad';}}\n};assert.throws(TypeError,()=>{var obj=new AggregateError(case1);},\"sample\");" = none := by kernel_rfl
example : inspect .failures "var case1={[Symbol.iterator](){return {next(){return 'bad';}}\n}}\nassert.throws(TypeError,()=>{var obj=new AggregateError(case1);},\"sample\");" = none := by kernel_rfl

example : inspect .array "var count=0;var values=[];var case1={[Symbol.iterator](){return {next(){count+=1;return {done: count===5,get value(){values.push(count)}};}};}};new AggregateError(case1);assert.sameValue(count,5);assert.compareArray(values,[1,2,3,4]);assert.throws(TypeError,()=>{new AggregateError();},\"probe\");" = some true := by kernel_rfl
example : inspect .order "let sequence=[];const message={toString(){sequence.push(1);return \"probe\";}};const errors={[Symbol.iterator](){sequence.push(2);return {next(){sequence.push(3);return {done:true};}};}};new AggregateError(errors,message);assert.sameValue(sequence.length,3);checkSequence(sequence);" = some true := by kernel_rfl
example : inspect .failures "var case1={get [Symbol.iterator](){throw new Test262Error();}};assert.throws(Test262Error,()=>{var obj=new AggregateError(case1);},\"sample\");" = some true := by kernel_rfl
example : inspect .failures "var case1={get [Symbol.iterator](){return {};}};assert.throws(TypeError,()=>{var obj=new AggregateError(case1);},\"sample\");" = some true := by kernel_rfl
example : inspect .failures "var case1={[Symbol.iterator](){throw new Test262Error();}};assert.throws(Test262Error,()=>{var obj=new AggregateError(case1);},\"sample\");" = some true := by kernel_rfl
example : inspect .failures "var case1={[Symbol.iterator](){return 'string-data';}};assert.throws(TypeError,()=>{var obj=new AggregateError(case1);},\"sample\");" = some true := by kernel_rfl
example : inspect .failures "var case1={[Symbol.iterator](){return undefined;}};assert.throws(TypeError,()=>{var obj=new AggregateError(case1);},\"sample\");" = some true := by kernel_rfl
example : inspect .failures "var case1={[Symbol.iterator](){return {get next(){throw new Test262Error();}};}};assert.throws(Test262Error,()=>{var obj=new AggregateError(case1);},\"sample\");" = some true := by kernel_rfl
example : inspect .failures "var case1={[Symbol.iterator](){return {get next(){return {};}};}};assert.throws(TypeError,()=>{var obj=new AggregateError(case1);},\"sample\");" = some true := by kernel_rfl
example : inspect .failures "var case1={[Symbol.iterator](){return {next(){throw new Test262Error();}};}};assert.throws(Test262Error,()=>{var obj=new AggregateError(case1);},\"sample\");" = some true := by kernel_rfl
example : inspect .failures "var case1={[Symbol.iterator](){return {next(){return undefined;}};}};assert.throws(TypeError,()=>{var obj=new AggregateError(case1);},\"sample\");" = some true := by kernel_rfl
example : inspect .failures "var case1={[Symbol.iterator](){return {next(){return 'bad';}};}};assert.throws(TypeError,()=>{var obj=new AggregateError(case1);},\"sample\");" = some true := by kernel_rfl
example : inspect .failures "var case1={[Symbol.iterator](){return {next(){return {get done(){throw new Test262Error();}};}};}};assert.throws(Test262Error,()=>{var obj=new AggregateError(case1);},\"sample\");" = some true := by kernel_rfl
example : inspect .order "let sequence=[];const message={toString(){sequence.push(3);return \"probe\";}};const errors={[Symbol.iterator](){sequence.push(2);return {next(){sequence.push(3);return {done:true};}};}};new AggregateError(errors,message);assert.sameValue(sequence.length,3);checkSequence(sequence);" = some false := by kernel_rfl
example : inspect .order "let sequence=[];const message={toString(){sequence.push(1);return \"probe\";}};const errors={[Symbol.iterator](){sequence.push(2);return {next(){sequence.push(3);return {done:true};}};}};new AggregateError(errors,message);assert.sameValue(sequence.length,2);checkSequence(sequence);" = some false := by kernel_rfl
example : inspect .order "let sequence=[];const message={toString(){sequence.push(1);return\n\"probe\";}};const errors={[Symbol.iterator](){sequence.push(2);return {next(){sequence.push(3);return {done:true};}};}};new AggregateError(errors,message);assert.sameValue(sequence.length,3);checkSequence(sequence);" = none := by kernel_rfl
example : inspect .array "var count=0;var values=[];var case1={[Symbol.iterator](){return {next(){count+=1;return {done: count===0,get value(){values.push(count)}};}};}};new AggregateError(case1);assert.sameValue(count,5);assert.compareArray(values,[1,2,3,4]);assert.throws(TypeError,()=>{new AggregateError();},\"probe\");" = none := by kernel_rfl
example : inspect .array "var count=0;var values=[];var case1={[Symbol.iterator](){return {next(){count+=1;return {done: count===6,get value(){values.push(count)}};}};}};new AggregateError(case1);assert.sameValue(count,5);assert.compareArray(values,[1,2,3,4]);assert.throws(TypeError,()=>{new AggregateError();},\"probe\");" = some false := by kernel_rfl
example : inspect .array "var count=0;var values=[];var case1={[Symbol.iterator](){return {next(){count+=1;return {done: count===5,get value(){values.push(count)}};}};}};new AggregateError(case1);assert.sameValue(count,5);assert.compareArray(values,[1,3,4,5]);assert.throws(TypeError,()=>{new AggregateError();},\"probe\");" = some false := by kernel_rfl
example : inspect .array "var count=0;var values=[];var case1={[Symbol.iterator](){return {next(){count+=2;return {done: count===5,get value(){values.push(count)}};}};}};new AggregateError(case1);assert.sameValue(count,5);assert.compareArray(values,[1,2,3,4]);assert.throws(TypeError,()=>{new AggregateError();},\"probe\");" = none := by kernel_rfl
example : inspect .array "var count=0;var values=[];var case1={[Symbol.iterator](){return {next(){count+=1;return {done: count===5,get value(){values.push(count)}};}};}};new AggregateError(case1);assert.sameValue(count,5);assert.compareArray(values,[1,2,3,4]);assert.throws(Test262Error,()=>{new AggregateError();},\"probe\");" = none := by kernel_rfl
example : inspect .failures "var case1={get [Symbol.iterator](){return {};}};assert.throws(Test262Error,()=>{var obj=new AggregateError(case1);},\"sample\");" = some false := by kernel_rfl
example : inspect .failures "var case1={get [Symbol.iterator](){throw\nnew Test262Error();}};assert.throws(Test262Error,()=>{var obj=new AggregateError(case1);},\"sample\");" = none := by kernel_rfl
example : inspect .failures "var case1={[Symbol.iterator](){return /*\n*/ {next(){return {get done(){throw new Test262Error();}};}};}};assert.throws(Test262Error,()=>{var obj=new AggregateError(case1);},\"sample\");" = none := by kernel_rfl
example : inspect .failures "var case1={get [Symbol.iterator](){throw new Test262Error();}};assert.throws(Test262Error,()\n=>{var obj=new AggregateError(case1);},\"sample\");" = none := by kernel_rfl
example : inspect .failures "var case1={[Symbol.iterator](){throw new Test262Error();}};assert.throws(Test262Error,()=>{var obj=new AggregateError(case2);},\"sample\");" = none := by kernel_rfl
example : inspect .failures "var case1={[Symbol.iterator](){return 'string-data';}};assert.throws(TypeError,()=>{var obj=new AggregateError(case1);},\"sample\");var case1={[Symbol.iterator](){return undefined;}};assert.throws(TypeError,()=>{var obj=new AggregateError(case1);},\"sample\");" = some false := by kernel_rfl
example : inspect .failures "var case2={get [Symbol.iterator](){return {};}};assert.throws(TypeError,()=>{var obj=new AggregateError(case2);},\"sample\");" = some false := by kernel_rfl
example : inspect .failures "var count=0;var values=[];var case1={[Symbol.iterator](){return {next(){count+=1;return {done: count===5,get value(){values.push(count)}};}};}};new AggregateError(case1);assert.sameValue(count,5);assert.compareArray(values,[1,2,3,4]);assert.throws(TypeError,()=>{new AggregateError();},\"probe\");" = some false := by kernel_rfl
example : inspect .order "var count=0;var values=[];var case1={[Symbol.iterator](){return {next(){count+=1;return {done: count===5,get value(){values.push(count)}};}};}};new AggregateError(case1);assert.sameValue(count,5);assert.compareArray(values,[1,2,3,4]);assert.throws(TypeError,()=>{new AggregateError();},\"probe\");" = some false := by kernel_rfl
example : inspect .array "let sequence=[];const message={toString(){sequence.push(1);return \"probe\";}};const errors={[Symbol.iterator](){sequence.push(2);return {next(){sequence.push(3);return {done:true};}};}};new AggregateError(errors,message);assert.sameValue(sequence.length,3);checkSequence(sequence);" = some false := by kernel_rfl
example : inspect .order "let sequence=[];const message={toString(){sequence.push(1);return \"probe\";}};const errors={[Symbol.iterator](){sequence.push(2);return {next(){sequence.push(3);return {done:true};}};}};new AggregateError(errors,message);assert.sameValue(sequence.length,3);checkSequence(sequence);bad();" = none := by kernel_rfl

end JsProof.Test262.AggregateIter.Tests

#print axioms JsProof.Test262.AggregateIter.V
#print axioms JsProof.Test262.AggregateIter.Receipt
#print axioms JsProof.Test262.AggregateIter.errorsKey
#print axioms JsProof.Test262.AggregateIter.publish
#print axioms JsProof.Test262.AggregateIter.Published
#print axioms JsProof.Test262.AggregateIter.publish_iff
#print axioms JsProof.Test262.AggregateIter.finish
#print axioms JsProof.Test262.AggregateIter.Finished
#print axioms JsProof.Test262.AggregateIter.finish_iff
#print axioms JsProof.Test262.AggregateIter.consume
#print axioms JsProof.Test262.AggregateIter.Consumed
#print axioms JsProof.Test262.AggregateIter.consume_iff
#print axioms JsProof.Test262.AggregateIter.Consumed.deterministic
#print axioms JsProof.Test262.AggregateIter.no_publication
#print axioms JsProof.Test262.AggregateIter.Failure
#print axioms JsProof.Test262.AggregateIter.Actions
#print axioms JsProof.Test262.AggregateIter.Scenario
#print axioms JsProof.Test262.AggregateIter.Op
#print axioms JsProof.Test262.AggregateIter.Memory
#print axioms JsProof.Test262.AggregateIter.Store
#print axioms JsProof.Test262.AggregateIter.End
#print axioms JsProof.Test262.AggregateIter.plain
#print axioms JsProof.Test262.AggregateIter.method
#print axioms JsProof.Test262.AggregateIter.accessor
#print axioms JsProof.Test262.AggregateIter.symbol
#print axioms JsProof.Test262.AggregateIter.tag
#print axioms JsProof.Test262.AggregateIter.root
#print axioms JsProof.Test262.AggregateIter.proto
#print axioms JsProof.Test262.AggregateIter.ctor
#print axioms JsProof.Test262.AggregateIter.sender
#print axioms JsProof.Test262.AggregateIter.arrayRoot
#print axioms JsProof.Test262.AggregateIter.firstId
#print axioms JsProof.Test262.AggregateIter.constructor
#print axioms JsProof.Test262.AggregateIter.Scenario.input
#print axioms JsProof.Test262.AggregateIter.Scenario.stream
#print axioms JsProof.Test262.AggregateIter.initial
#print axioms JsProof.Test262.AggregateIter.mark
#print axioms JsProof.Test262.AggregateIter.push
#print axioms JsProof.Test262.AggregateIter.invalid
#print axioms JsProof.Test262.AggregateIter.fresh
#print axioms JsProof.Test262.AggregateIter.rejectTest
#print axioms JsProof.Test262.AggregateIter.rejected
#print axioms JsProof.Test262.AggregateIter.deliver
#print axioms JsProof.Test262.AggregateIter.makeIterator
#print axioms JsProof.Test262.AggregateIter.openIterator
#print axioms JsProof.Test262.AggregateIter.counted
#print axioms JsProof.Test262.AggregateIter.advance
#print axioms JsProof.Test262.AggregateIter.dispatch
#print axioms JsProof.Test262.AggregateIter.hooks
#print axioms JsProof.Test262.AggregateIter.convert
#print axioms JsProof.Test262.AggregateIter.ops
#print axioms JsProof.Test262.AggregateIter.Scenario.message
#print axioms JsProof.Test262.AggregateIter.post
#print axioms JsProof.Test262.AggregateIter.run
#print axioms JsProof.Test262.AggregateIter.started
#print axioms JsProof.Test262.AggregateIter.lookup
#print axioms JsProof.Test262.AggregateIter.prepared
#print axioms JsProof.Test262.AggregateIter.run_iff
#print axioms JsProof.Test262.AggregateIter.missing
#print axioms JsProof.Test262.AggregateIter.omitted
#print axioms JsProof.Test262.AggregateIter.Failure.user
#print axioms JsProof.Test262.AggregateIter.Failure.phase
#print axioms JsProof.Test262.AggregateIter.Failure.events
#print axioms JsProof.Test262.AggregateIter.Failure.start
#print axioms JsProof.Test262.AggregateIter.Failure.steps
#print axioms JsProof.Test262.AggregateIter.Failure.receipt
#print axioms JsProof.Test262.AggregateIter.Failure.heap
#print axioms JsProof.Test262.AggregateIter.Failure.thrown
#print axioms JsProof.Test262.AggregateIter.Failure.reason
#print axioms JsProof.Test262.AggregateIter.Failure.executed
#print axioms JsProof.Test262.AggregateIter.Failure.effects
#print axioms JsProof.Test262.AggregateIter.Failure.constructor
#print axioms JsProof.Test262.AggregateIter.Failure.complete
#print axioms JsProof.Test262.AggregateIter.Recorded
#print axioms JsProof.Test262.AggregateIter.failure_iff
#print axioms JsProof.Test262.AggregateIter.counter
#print axioms JsProof.Test262.AggregateIter.active
#print axioms JsProof.Test262.AggregateIter.stream
#print axioms JsProof.Test262.AggregateIter.counterOps
#print axioms JsProof.Test262.AggregateIter.acquire
#print axioms JsProof.Test262.AggregateIter.result
#print axioms JsProof.Test262.AggregateIter.send
#print axioms JsProof.Test262.AggregateIter.live_result
#print axioms JsProof.Test262.AggregateIter.read_done
#print axioms JsProof.Test262.AggregateIter.read_value
#print axioms JsProof.Test262.AggregateIter.one_step
#print axioms JsProof.Test262.AggregateIter.logged
#print axioms JsProof.Test262.AggregateIter.events
#print axioms JsProof.Test262.AggregateIter.Prefix
#print axioms JsProof.Test262.AggregateIter.result_prefix
#print axioms JsProof.Test262.AggregateIter.Drained
#print axioms JsProof.Test262.AggregateIter.drain
#print axioms JsProof.Test262.AggregateIter.expanded
#print axioms JsProof.Test262.AggregateIter.Saved
#print axioms JsProof.Test262.AggregateIter.save
#print axioms JsProof.Test262.AggregateIter.AbsentInput
#print axioms JsProof.Test262.AggregateIter.Counted
#print axioms JsProof.Test262.AggregateIter.counted_all
#print axioms JsProof.Test262.AggregateIter.count_number
#print axioms JsProof.Test262.AggregateIter.count_equal
#print axioms JsProof.Test262.AggregateIter.Reading
#print axioms JsProof.Test262.AggregateIter.Reading.ok
#print axioms JsProof.Test262.AggregateIter.Reading.Observed
#print axioms JsProof.Test262.AggregateIter.reading_iff
#print axioms JsProof.Test262.AggregateIter.convertHeap
#print axioms JsProof.Test262.AggregateIter.withMessage
#print axioms JsProof.Test262.AggregateIter.withIterator
#print axioms JsProof.Test262.AggregateIter.concluded
#print axioms JsProof.Test262.AggregateIter.first_action
#print axioms JsProof.Test262.AggregateIter.orderedOps
#print axioms JsProof.Test262.AggregateIter.following
#print axioms JsProof.Test262.AggregateIter.InOrder
#print axioms JsProof.Test262.AggregateIter.order
#print axioms JsProof.Test262.AggregateIter.orderOk
#print axioms JsProof.Test262.AggregateIter.Ordered
#print axioms JsProof.Test262.AggregateIter.order_iff
#print axioms JsProof.Test262.AggregateIter.Check
#print axioms JsProof.Test262.AggregateIter.correct
#print axioms JsProof.Test262.AggregateIter.success
#print axioms JsProof.Test262.AggregateIter.id
#print axioms JsProof.Test262.AggregateIter.consistent
#print axioms JsProof.Test262.AggregateIter.Series
#print axioms JsProof.Test262.AggregateIter.checked
#print axioms JsProof.Test262.AggregateIter.Mode
#print axioms JsProof.Test262.AggregateIter.Program
#print axioms JsProof.Test262.AggregateIter.Program.mode
#print axioms JsProof.Test262.AggregateIter.approved
#print axioms JsProof.Test262.AggregateIter.Observed
#print axioms JsProof.Test262.AggregateIter.approved_iff
#print axioms JsProof.Test262.AggregateIter.lex
#print axioms JsProof.Test262.AggregateIter.tagName
#print axioms JsProof.Test262.AggregateIter.methodHead
#print axioms JsProof.Test262.AggregateIter.finishMethod
#print axioms JsProof.Test262.AggregateIter.ends
#print axioms JsProof.Test262.AggregateIter.attempt
#print axioms JsProof.Test262.AggregateIter.raises
#print axioms JsProof.Test262.AggregateIter.returnsObject
#print axioms JsProof.Test262.AggregateIter.getterBody
#print axioms JsProof.Test262.AggregateIter.primitive
#print axioms JsProof.Test262.AggregateIter.nextBody
#print axioms JsProof.Test262.AggregateIter.readFailure
#print axioms JsProof.Test262.AggregateIter.arrow
#print axioms JsProof.Test262.AggregateIter.unitCase
#print axioms JsProof.Test262.AggregateIter.casesRead
#print axioms JsProof.Test262.AggregateIter.same
#print axioms JsProof.Test262.AggregateIter.callHead
#print axioms JsProof.Test262.AggregateIter.nextHead
#print axioms JsProof.Test262.AggregateIter.expectedValues
#print axioms JsProof.Test262.AggregateIter.counterBody
#print axioms JsProof.Test262.AggregateIter.logPush
#print axioms JsProof.Test262.AggregateIter.orderBody
#print axioms JsProof.Test262.AggregateIter.parse
#print axioms JsProof.Test262.AggregateIter.Pass
#print axioms JsProof.Test262.AggregateIter.verified
#print axioms JsProof.Test262.AggregateIter.Pass.replay
#print axioms JsProof.Test262.AggregateIter.decode
#print axioms JsProof.Test262.AggregateIter.Sections
#print axioms JsProof.Test262.AggregateIter.ScriptTree
#print axioms JsProof.Test262.AggregateIter.leaf
#print axioms JsProof.Test262.AggregateIter.pair
#print axioms JsProof.Test262.AggregateIter.Sections.nonempty
#print axioms JsProof.Test262.AggregateIter.FailurePass
#print axioms JsProof.Test262.AggregateIter.failures
#print axioms JsProof.Test262.AggregateIter.FailurePass.replay
