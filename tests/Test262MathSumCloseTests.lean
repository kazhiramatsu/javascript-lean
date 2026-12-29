import Test262MathSumClose
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.MathSumClose.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example : (Probe.check ⟨[.nan,.negInfinity],[.ofNat 1],.ofNat 1⟩) = false := by kernel_rfl
example : MathSum.total [.negInfinity,.posInfinity] = .nan := by kernel_rfl
example : approved ⟨[],[],[],.ofNat 0,.ofNat 1,.ofNat 0⟩ = false := by kernel_rfl
example : approved ⟨[],[],[],.ofNat 0,.ofNat 0,.ofNat 1⟩ = false := by kernel_rfl
example : approved ⟨[],[],[],.ofNat 1,.ofNat 1,.ofNat 1⟩ = false := by kernel_rfl
example : (lex "valueOf:function(){++coercions;throw /*\n*/new Test262Error('x');}").toOption.bind
    (trap "valueOf") = none := by kernel_rfl
example : (lex "var nextCalls=0;var returnCalls=0;var iterator={next:function(){++nextCalls;return\n{done:false,value:objectWithValueOf};},return:function(){++returnCalls;return {};}};var iterable={[Symbol.iterator]:function(){return iterator;}};assert.throws(TypeError,function(){Math.sumPrecise(iterable);});").toOption.bind custom = none := by kernel_rfl

example : inspect "assert.throws(TypeError,function(){Math.sumPrecise([{}]);});\nassert.throws(TypeError,function(){Math.sumPrecise([0n]);});\nvar coercions=0;var objectWithValueOf={valueOf:function(){++coercions;throw new Test262Error('unexpected conversion');},toString:function(){++coercions;throw new Test262Error('unexpected string');}};\nassert.throws(TypeError,function(){Math.sumPrecise([42,objectWithValueOf,NaN]);});assert.sameValue(coercions,0);\nassert.throws(TypeError,function(){Math.sumPrecise([NaN,7,objectWithValueOf]);});assert.sameValue(coercions,0);\nassert.throws(TypeError,function(){Math.sumPrecise([Infinity,-Infinity,objectWithValueOf,4]);});assert.sameValue(coercions,0);\nassert.throws(TypeError,function(){Math.sumPrecise([objectWithValueOf,5]);});assert.sameValue(coercions,0);\nvar nextCalls=0;var returnCalls=0;var iterator={next:function(){++nextCalls;return {done:false,value:objectWithValueOf};},return:function(){++returnCalls;return {};}};\nvar iterable={[Symbol.iterator]:function(){return iterator;}};\nassert.throws(TypeError,function(){Math.sumPrecise(iterable);});\nassert.sameValue(coercions,0);assert.sameValue(nextCalls,1);assert.sameValue(returnCalls,1);" = some true := by kernel_rfl
example : inspect "assert.throws(TypeError,function(){Math.sumPrecise([{}]);});assert.throws(TypeError,function(){Math.sumPrecise([0nx]);});" = none := by kernel_rfl
example : inspect "assert.throws(TypeError,function(){Math.sumPrecise([{}]);});assert.throws(TypeError,function(){Math.sumPrecise([0 n]);});" = none := by kernel_rfl

end JsProof.Test262.MathSumClose.Tests

#print axioms JsProof.Test262.MathSumClose.Counts
#print axioms JsProof.Test262.MathSumClose.Counts.next
#print axioms JsProof.Test262.MathSumClose.Counts.closed
#print axioms JsProof.Test262.MathSumClose.Counts.touched
#print axioms JsProof.Test262.MathSumClose.Memory
#print axioms JsProof.Test262.MathSumClose.poisoned
#print axioms JsProof.Test262.MathSumClose.valueOfKey
#print axioms JsProof.Test262.MathSumClose.toStringKey
#print axioms JsProof.Test262.MathSumClose.poisonObject
#print axioms JsProof.Test262.MathSumClose.receiver
#print axioms JsProof.Test262.MathSumClose.iterator
#print axioms JsProof.Test262.MathSumClose.result
#print axioms JsProof.Test262.MathSumClose.realm
#print axioms JsProof.Test262.MathSumClose.updated
#print axioms JsProof.Test262.MathSumClose.make
#print axioms JsProof.Test262.MathSumClose.poisonCall
#print axioms JsProof.Test262.MathSumClose.dispatch
#print axioms JsProof.Test262.MathSumClose.hooks
#print axioms JsProof.Test262.MathSumClose.record
#print axioms JsProof.Test262.MathSumClose.afterNext
#print axioms JsProof.Test262.MathSumClose.last
#print axioms JsProof.Test262.MathSumClose.live_poison
#print axioms JsProof.Test262.MathSumClose.input
#print axioms JsProof.Test262.MathSumClose.Interrupt
#print axioms JsProof.Test262.MathSumClose.interrupt
#print axioms JsProof.Test262.MathSumClose.only_next_and_return
#print axioms JsProof.Test262.MathSumClose.pending_type_error
#print axioms JsProof.Test262.MathSumClose.layout
#print axioms JsProof.Test262.MathSumClose.w
#print axioms JsProof.Test262.MathSumClose.Preserves
#print axioms JsProof.Test262.MathSumClose.Preserves.compose
#print axioms JsProof.Test262.MathSumClose.allocate_stable
#print axioms JsProof.Test262.MathSumClose.absent
#print axioms JsProof.Test262.MathSumClose.Window
#print axioms JsProof.Test262.MathSumClose.dense
#print axioms JsProof.Test262.MathSumClose.One
#print axioms JsProof.Test262.MathSumClose.head
#print axioms JsProof.Test262.MathSumClose.values
#print axioms JsProof.Test262.MathSumClose.Reached
#print axioms JsProof.Test262.MathSumClose.Reached.suffix
#print axioms JsProof.Test262.MathSumClose.until_invalid
#print axioms JsProof.Test262.MathSumClose.launch
#print axioms JsProof.Test262.MathSumClose.Breaks
#print axioms JsProof.Test262.MathSumClose.breaks
#print axioms JsProof.Test262.MathSumClose.zero
#print axioms JsProof.Test262.MathSumClose.bigintZero
#print axioms JsProof.Test262.MathSumClose.plain
#print axioms JsProof.Test262.MathSumClose.Probe
#print axioms JsProof.Test262.MathSumClose.Probe.slots
#print axioms JsProof.Test262.MathSumClose.Probe.check
#print axioms JsProof.Test262.MathSumClose.Probe.Ran
#print axioms JsProof.Test262.MathSumClose.Probe.check_iff
#print axioms JsProof.Test262.MathSumClose.checks
#print axioms JsProof.Test262.MathSumClose.Checked
#print axioms JsProof.Test262.MathSumClose.checks_iff
#print axioms JsProof.Test262.MathSumClose.Checked.member
#print axioms JsProof.Test262.MathSumClose.Program
#print axioms JsProof.Test262.MathSumClose.approved
#print axioms JsProof.Test262.MathSumClose.Runs
#print axioms JsProof.Test262.MathSumClose.approved_iff
#print axioms JsProof.Test262.MathSumClose.Runs.counters
#print axioms JsProof.Test262.MathSumClose.Piece
#print axioms JsProof.Test262.MathSumClose.Tokens
#print axioms JsProof.Test262.MathSumClose.scan
#print axioms JsProof.Test262.MathSumClose.lex
#print axioms JsProof.Test262.MathSumClose.take
#print axioms JsProof.Test262.MathSumClose.opening
#print axioms JsProof.Test262.MathSumClose.closing
#print axioms JsProof.Test262.MathSumClose.count
#print axioms JsProof.Test262.MathSumClose.trap
#print axioms JsProof.Test262.MathSumClose.numeric
#print axioms JsProof.Test262.MathSumClose.beforePoison
#print axioms JsProof.Test262.MathSumClose.afterPoison
#print axioms JsProof.Test262.MathSumClose.probe
#print axioms JsProof.Test262.MathSumClose.init
#print axioms JsProof.Test262.MathSumClose.method
#print axioms JsProof.Test262.MathSumClose.custom
#print axioms JsProof.Test262.MathSumClose.parse
#print axioms JsProof.Test262.MathSumClose.Pass
#print axioms JsProof.Test262.MathSumClose.verified
#print axioms JsProof.Test262.MathSumClose.Pass.replay
#print axioms JsProof.Test262.MathSumClose.Pass.counts
