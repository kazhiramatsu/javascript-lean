import Test262MathSumIterator
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.MathSumIterator.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example : MathSum.sum [Number.ofNat 5,Number.ofNat 6,Number.ofNat 2] = Number.ofNat 13 :=
  by kernel_rfl

example : inspect "assert.sameValue(Math.sumPrecise([7,1,2]),10);\nfunction* gen(){ yield 5;yield 6;yield 2; }\nassert.sameValue(Math.sumPrecise(gen()),13);\nvar overridenArray=[19];\noverridenArray[Symbol.iterator]=gen;\nassert.sameValue(Math.sumPrecise(overridenArray),13);\nassert.throws(TypeError,function(){Math.sumPrecise();});\nassert.throws(TypeError,function(){Math.sumPrecise(5,9);});\nassert.throws(TypeError,function(){Math.sumPrecise({});});" = some true := by kernel_rfl
example : inspect "assert.sameValue(Math.sumPrecise([7,1,2]),10);\nfunction* gen(){ yield 5;yield 6;yield 2; }\nassert.sameValue(Math.sumPrecise(gen()),13);\nvar overridenArray=[19];\noverridenArray[Symbol.iterator]=gen;\nassert.sameValue(Math.sumPrecise(overridenArray),19);\nassert.throws(TypeError,function(){Math.sumPrecise();});\nassert.throws(TypeError,function(){Math.sumPrecise(5,9);});\nassert.throws(TypeError,function(){Math.sumPrecise({});});" = some false := by kernel_rfl
example : inspect "assert.sameValue(Math.sumPrecise([7,1,2]),10);\nfunction* gen(){ yield /*\n*/5;yield 6;yield 2; }\nassert.sameValue(Math.sumPrecise(gen()),13);\nvar overridenArray=[19];\noverridenArray[Symbol.iterator]=gen;\nassert.sameValue(Math.sumPrecise(overridenArray),13);\nassert.throws(TypeError,function(){Math.sumPrecise();});\nassert.throws(TypeError,function(){Math.sumPrecise(5,9);});\nassert.throws(TypeError,function(){Math.sumPrecise({});});" = none := by kernel_rfl
example : inspect "assert.sameValue(Math.sumPrecise([7,1,2]),10);\nfunction* gen(){ yield 5;yield 6;yield 2; }\nassert.sameValue(Math.sumPrecise(gen()),13);\nvar overridenArray=[19];\noverridenArray[Symbol.asyncIterator]=gen;\nassert.sameValue(Math.sumPrecise(overridenArray),13);\nassert.throws(TypeError,function(){Math.sumPrecise();});\nassert.throws(TypeError,function(){Math.sumPrecise(5,9);});\nassert.throws(TypeError,function(){Math.sumPrecise({});});" = none := by kernel_rfl
example : inspect "assert.sameValue(Math.sumPrecise([7,1,2]),10);\nfunction* gen(){ yield 5;yield 6;yield 2; }\nassert.sameValue(Math.sumPrecise(gen()),13);\nvar overridenArray=[19];\noverridenArray[Symbol.iterator]=gen;\nassert.sameValue(Math.sumPrecise(overridenArray),13);\nassert.throws(TypeError,function(){Math.sumPrecise();});\nassert.throws(TypeError,function(){Math.sumPrecise(5,0x8);});\nassert.throws(TypeError,function(){Math.sumPrecise({});});" = none := by kernel_rfl
example : inspect "assert.sameValue(Math.sumPrecise([7,1,2]),10);\nfunction* gen(){ yield 5;yield 6;yield 2; }\nassert.sameValue(Math.sumPrecise(gen()),13);\nvar overridenArray=[19];\noverridenArray[Symbol.iterator]=gen;\nassert.sameValue(Math.sumPrecise(overridenArray),13);\nassert.throws(TypeError,function(){Math.sumPrecise();});\nassert.throws(TypeError,function(){Math.sumPrecise(5,9);});\nassert.throws(TypeError,function(){Math.sumPrecise([]);});" = none := by kernel_rfl
example : inspect "assert.sameValue(Math.sumPrecise([7,1,2]),10);\nfunction* gen(){ yield 5;yield 6;yield 2; }\nassert.sameValue(Math.sumPrecise(gen()),13);\nvar overridenArray=[19];\noverridenArray[Symbol.iterator]=gen;\nassert.sameValue(Math.sumPrecise(overridenArray),13);\nassert.throws(TypeError,function(){Math.sumPrecise();});\nassert.throws(TypeError,function(){Math.sumPrecise(5,9);});\nassert.throws(TypeError,function(){Math.sumPrecise({});});gen()" = none := by kernel_rfl

end JsProof.Test262.MathSumIterator.Tests

#print axioms JsProof.Test262.MathSumIterator.Cell
#print axioms JsProof.Test262.MathSumIterator.Memory
#print axioms JsProof.Test262.MathSumIterator.slot
#print axioms JsProof.Test262.MathSumIterator.set
#print axioms JsProof.Test262.MathSumIterator.output
#print axioms JsProof.Test262.MathSumIterator.enter
#print axioms JsProof.Test262.MathSumIterator.machine
#print axioms JsProof.Test262.MathSumIterator.running
#print axioms JsProof.Test262.MathSumIterator.reject_reentry
#print axioms JsProof.Test262.MathSumIterator.ready
#print axioms JsProof.Test262.MathSumIterator.started
#print axioms JsProof.Test262.MathSumIterator.stopped
#print axioms JsProof.Test262.MathSumIterator.Emits
#print axioms JsProof.Test262.MathSumIterator.produced
#print axioms JsProof.Test262.MathSumIterator.yield_one
#print axioms JsProof.Test262.MathSumIterator.exhausted
#print axioms JsProof.Test262.MathSumIterator.iteratorKey
#print axioms JsProof.Test262.MathSumIterator.arrayPrototype
#print axioms JsProof.Test262.MathSumIterator.generatorPrototype
#print axioms JsProof.Test262.MathSumIterator.iteratorPrototype
#print axioms JsProof.Test262.MathSumIterator.base
#print axioms JsProof.Test262.MathSumIterator.generate
#print axioms JsProof.Test262.MathSumIterator.singleton
#print axioms JsProof.Test262.MathSumIterator.original
#print axioms JsProof.Test262.MathSumIterator.overridden
#print axioms JsProof.Test262.MathSumIterator.assigned
#print axioms JsProof.Test262.MathSumIterator.proceed
#print axioms JsProof.Test262.MathSumIterator.dispatch
#print axioms JsProof.Test262.MathSumIterator.hooks
#print axioms JsProof.Test262.MathSumIterator.acquired
#print axioms JsProof.Test262.MathSumIterator.direct
#print axioms JsProof.Test262.MathSumIterator.custom
#print axioms JsProof.Test262.MathSumIterator.emptyObject
#print axioms JsProof.Test262.MathSumIterator.boxedNumber
#print axioms JsProof.Test262.MathSumIterator.no_method
#print axioms JsProof.Test262.MathSumIterator.Emits.advance
#print axioms JsProof.Test262.MathSumIterator.Emits.done
#print axioms JsProof.Test262.MathSumIterator.Emits.value
#print axioms JsProof.Test262.MathSumIterator.Visits
#print axioms JsProof.Test262.MathSumIterator.visit
#print axioms JsProof.Test262.MathSumIterator.Visits.completed
#print axioms JsProof.Test262.MathSumIterator.Visits.preserve
#print axioms JsProof.Test262.MathSumIterator.Visits.returns
#print axioms JsProof.Test262.MathSumIterator.Program
#print axioms JsProof.Test262.MathSumIterator.Rejected
#print axioms JsProof.Test262.MathSumIterator.invalid
#print axioms JsProof.Test262.MathSumIterator.initial
#print axioms JsProof.Test262.MathSumIterator.start_visits
#print axioms JsProof.Test262.MathSumIterator.check
#print axioms JsProof.Test262.MathSumIterator.check_iff
#print axioms JsProof.Test262.MathSumIterator.approved
#print axioms JsProof.Test262.MathSumIterator.Runs
#print axioms JsProof.Test262.MathSumIterator.approved_iff
#print axioms JsProof.Test262.MathSumIterator.Runs.array
#print axioms JsProof.Test262.MathSumIterator.Runs.same
#print axioms JsProof.Test262.MathSumIterator.Runs.preserved
#print axioms JsProof.Test262.MathSumIterator.Tokens
#print axioms JsProof.Test262.MathSumIterator.lex
#print axioms JsProof.Test262.MathSumIterator.take
#print axioms JsProof.Test262.MathSumIterator.array
#print axioms JsProof.Test262.MathSumIterator.body
#print axioms JsProof.Test262.MathSumIterator.call
#print axioms JsProof.Test262.MathSumIterator.assertion
#print axioms JsProof.Test262.MathSumIterator.expected
#print axioms JsProof.Test262.MathSumIterator.opening
#print axioms JsProof.Test262.MathSumIterator.closing
#print axioms JsProof.Test262.MathSumIterator.parse
#print axioms JsProof.Test262.MathSumIterator.Pass
#print axioms JsProof.Test262.MathSumIterator.verified
#print axioms JsProof.Test262.MathSumIterator.Pass.replay
#print axioms JsProof.Test262.MathSumIterator.Pass.iterator_override
