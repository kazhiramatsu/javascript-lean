import Test262MathSum
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.MathSum.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example : step 0 .nan .other = .close .type := by kernel_rfl
example : step limit .nan .other = .close .range := by kernel_rfl
example : step limit .negative .endOfInput = .complete .negInfinity := by kernel_rfl
example : step limit .nan .abrupt = .propagate .abrupt := by kernel_rfl
example : finish (.finite 0) = .posZero := by kernel_rfl
example : total [.signed true 0,.posZero,.negZero] = .finite 0 := by kernel_rfl
example : sum [.ofInt 9007199254740992,.ofInt 1,.ofInt (-9007199254740992)] =
    .ofInt 1 := by kernel_rfl

example : inspect "// numeric\nassert.sameValue(Math.sumPrecise([-0,-0]),-0);\nassert.sameValue(Math.sumPrecise([1e308,1e308,-1e308,-1e308,0.2]),0.2);\nassert.sameValue(Math.sumPrecise([-Infinity,0,Infinity]),NaN);\n" = some true := by kernel_rfl
example : inspect "assert.sameValue(Math.sumPrecise([3e20,7,-3e20]),7);" = some true := by kernel_rfl
example : inspect "assert.sameValue(Math.sumPrecise([3e20,7,-3e20]),0);" = some false := by kernel_rfl
example : inspect "assert.sameValue(Math.sumPrecise([0,-0]),-0);" = some false := by kernel_rfl
example : inspect "assert.sameValue(Math.sumPrecise([]),0);" = some false := by kernel_rfl
example : inspect "assert.sameValue(Math.sumPrecise([]),-0);" = some true := by kernel_rfl
example : inspect "assert.sameValue(Math.sumPrecise([NaN,Infinity]),Infinity);" = some false := by kernel_rfl
example : inspect "assert.sameValue(Math.sumPrecise([1e-17,-1e-17]),0);" = some true := by kernel_rfl
example : inspect "assert.sameValue(Math.sumPrecise([Infinity,Infinity]),Infinity);" = some true := by kernel_rfl
example : inspect "assert.sameValue(Math.sumPrecise([-Infinity,0]),-Infinity);" = some true := by kernel_rfl
example : inspect "assert.sameValue(Math.sumPrecise([0n]),0);" = none := by kernel_rfl
example : inspect "assert.sameValue(Math.sumPrecise([0,,-1]),-1);" = none := by kernel_rfl
example : inspect "assert.sameValue(Math.sumPrecise([1e]),1);" = none := by kernel_rfl
example : inspect "// no call" = some false := by kernel_rfl
example : inspect "assert.sameValue(Math.sumPrecise([1]),1);/*\n*/" = none := by kernel_rfl
example : inspect "// text\rthrow 1;\nassert.sameValue(Math.sumPrecise([]),-0);" = none := by kernel_rfl


end JsProof.Test262.MathSum.Tests

#print axioms JsProof.Test262.MathSum.State
#print axioms JsProof.Test262.MathSum.part
#print axioms JsProof.Test262.MathSum.Classified
#print axioms JsProof.Test262.MathSum.classify
#print axioms JsProof.Test262.MathSum.combine
#print axioms JsProof.Test262.MathSum.combine_left
#print axioms JsProof.Test262.MathSum.combine_right
#print axioms JsProof.Test262.MathSum.combine_comm
#print axioms JsProof.Test262.MathSum.combine_assoc
#print axioms JsProof.Test262.MathSum.total
#print axioms JsProof.Test262.MathSum.total_append
#print axioms JsProof.Test262.MathSum.total_perm
#print axioms JsProof.Test262.MathSum.total_neg
#print axioms JsProof.Test262.MathSum.finish
#print axioms JsProof.Test262.MathSum.Rounded
#print axioms JsProof.Test262.MathSum.round_once
#print axioms JsProof.Test262.MathSum.finish_iff
#print axioms JsProof.Test262.MathSum.sum
#print axioms JsProof.Test262.MathSum.permute
#print axioms JsProof.Test262.MathSum.only_minus_zero
#print axioms JsProof.Test262.MathSum.Exact
#print axioms JsProof.Test262.MathSum.represents
#print axioms JsProof.Test262.MathSum.finite_part
#print axioms JsProof.Test262.MathSum.represents_add
#print axioms JsProof.Test262.MathSum.Exact.units
#print axioms JsProof.Test262.MathSum.Exact.nearest
#print axioms JsProof.Test262.MathSum.limit
#print axioms JsProof.Test262.MathSum.Failure
#print axioms JsProof.Test262.MathSum.Next
#print axioms JsProof.Test262.MathSum.Transition
#print axioms JsProof.Test262.MathSum.step
#print axioms JsProof.Test262.MathSum.invalid
#print axioms JsProof.Test262.MathSum.full
#print axioms JsProof.Test262.MathSum.consume
#print axioms JsProof.Test262.MathSum.Fold
#print axioms JsProof.Test262.MathSum.reached
#print axioms JsProof.Test262.MathSum.Fold.endpoints
#print axioms JsProof.Test262.MathSum.Fold.outcome
#print axioms JsProof.Test262.MathSum.fold_iff
#print axioms JsProof.Test262.MathSum.Summed
#print axioms JsProof.Test262.MathSum.folded
#print axioms JsProof.Test262.MathSum.summed_iff
#print axioms JsProof.Test262.MathSum.Summed.permute
#print axioms JsProof.Test262.MathSum.box
#print axioms JsProof.Test262.MathSum.Consume
#print axioms JsProof.Test262.MathSum.consume_array
#print axioms JsProof.Test262.MathSum.Consume.returns
#print axioms JsProof.Test262.MathSum.array
#print axioms JsProof.Test262.MathSum.Summed.literal
#print axioms JsProof.Test262.MathSum.Assertion
#print axioms JsProof.Test262.MathSum.Item
#print axioms JsProof.Test262.MathSum.Program
#print axioms JsProof.Test262.MathSum.Tokens
#print axioms JsProof.Test262.MathSum.unsigned
#print axioms JsProof.Test262.MathSum.operand
#print axioms JsProof.Test262.MathSum.arguments
#print axioms JsProof.Test262.MathSum.assertion
#print axioms JsProof.Test262.MathSum.decode
#print axioms JsProof.Test262.MathSum.check
#print axioms JsProof.Test262.MathSum.Proof
#print axioms JsProof.Test262.MathSum.check_iff
#print axioms JsProof.Test262.MathSum.lines
#print axioms JsProof.Test262.MathSum.lex
#print axioms JsProof.Test262.MathSum.parse
#print axioms JsProof.Test262.MathSum.has
#print axioms JsProof.Test262.MathSum.approved
#print axioms JsProof.Test262.MathSum.joinText
#print axioms JsProof.Test262.MathSum.Spells
#print axioms JsProof.Test262.MathSum.all_append
#print axioms JsProof.Test262.MathSum.all_iff
#print axioms JsProof.Test262.MathSum.has_iff
#print axioms JsProof.Test262.MathSum.Certificate
#print axioms JsProof.Test262.MathSum.leaf
#print axioms JsProof.Test262.MathSum.join
#print axioms JsProof.Test262.MathSum.Runs
#print axioms JsProof.Test262.MathSum.approved_iff
#print axioms JsProof.Test262.MathSum.Pass
#print axioms JsProof.Test262.MathSum.verified
#print axioms JsProof.Test262.MathSum.Pass.replay
