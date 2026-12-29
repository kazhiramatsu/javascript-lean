import Test262MathSqrt
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.MathSqrt.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example : root .negZero = .negZero := by kernel_rfl
example : root .nan = .nan := by kernel_rfl
example : root .negInfinity = .nan := by kernel_rfl
example : root .posInfinity = .posInfinity := by kernel_rfl
example : root (.ofInt (-9)) = .nan := by kernel_rfl
example : check .posZero .posZero = true := by kernel_rfl
example : check .posZero .negZero = false := by kernel_rfl
example : check (.ofNat 4) (.ofNat 2) = true := by kernel_rfl
example : check (.ofNat 9) (.ofNat 2) = false := by kernel_rfl
example : check (Number.fromMagnitude false 1) (Number.fromMagnitude false (486 * 2^52)) = true :=
  by kernel_rfl
example : check Decimal.maxValue (Number.fromMagnitude false 0x5fefffffffffffff) = true :=
  by kernel_rfl
example : decode " [1, 2.5],x" = none := by kernel_rfl
example : decode " [01, 1]," = none := by kernel_rfl
example : (Literal.read ⟨123456789012345678901,0⟩) = none := by kernel_rfl

example : inspect "\n// local arithmetic controls\nconst examples = [\n  [4, 2],\n  [0.25, 0.5],\n  [2, 1.4142135623730951],\n  [100000000000000000000, 1e10],\n  [2.25e-4, 0.015],\n];\n\nfor (let i = 0; i < examples.length; ++i) {\n  const example = examples[i];\n  assert.sameValue(Math.sqrt(example[0]), example[1], \"Math.sqrt(\" + example[0] + \") is \" + example[1]);\n}\n" = some true := by kernel_rfl
example : inspect "\n// local arithmetic controls\nconst examples = [\n  [4, 2.0000000000000004],\n  [0.25, 0.5],\n  [2, 1.4142135623730951],\n  [100000000000000000000, 1e10],\n  [2.25e-4, 0.015],\n];\n\nfor (let i = 0; i < examples.length; ++i) {\n  const example = examples[i];\n  assert.sameValue(Math.sqrt(example[0]), example[1], \"Math.sqrt(\" + example[0] + \") is \" + example[1]);\n}\n" = some false := by kernel_rfl
example : inspect "\n// local arithmetic controls\nconst examples = [\n  [4, 2],\n  [0.25, 0.5],\n  [2, 1.4142135623730951],\n  [100000000000000000000, 1e10],\n  [2.25e-4, 0.015],\n];\n\nfor (let i = 0; i < examples.length; i++) {\n  const example = examples[i];\n  assert.sameValue(Math.sqrt(example[0]), example[1], \"Math.sqrt(\" + example[0] + \") is \" + example[1]);\n}\n" = none := by kernel_rfl
example : inspect "\n// local arithmetic controls\nconst examples = [\n  [4, 2],\n  [0.25, 0.5],\n  [2, 1.4142135623730951],\n  [100000000000000000000, 1e10],\n  [2.25e-4, 0.015],\n];\n\nfor (let i = 0; i < examples.length; ++i) {\n  const example = examples[i];\n  assert.sameValue(Math.sqrt(example[1]), example[1], \"Math.sqrt(\" + example[0] + \") is \" + example[1]);\n}\n" = none := by kernel_rfl
-- The rounded decimal input lies high enough to move the answer one unit.
example : (decode "[6.4e-21,8e-11],").map Row.valid = some false := by kernel_rfl
example : (decode "[6.4e-21,8.000000000000001e-11],").map Row.valid = some true := by kernel_rfl
example : (root ((Literal.read ⟨64,-22⟩).getD .nan)).bits.toNat = 4455746132038476950 :=
  by kernel_rfl


end JsProof.Test262.MathSqrt.Tests

#print axioms JsProof.Test262.MathSqrt.square
#print axioms JsProof.Test262.MathSqrt.operand
#print axioms JsProof.Test262.MathSqrt.target
#print axioms JsProof.Test262.MathSqrt.midpoint
#print axioms JsProof.Test262.MathSqrt.Below
#print axioms JsProof.Test262.MathSqrt.midpoint_cut
#print axioms JsProof.Test262.MathSqrt.square_strict
#print axioms JsProof.Test262.MathSqrt.square_iff
#print axioms JsProof.Test262.MathSqrt.midpoint_left
#print axioms JsProof.Test262.MathSqrt.midpoint_right
#print axioms JsProof.Test262.MathSqrt.diagonal
#print axioms JsProof.Test262.MathSqrt.EvenWins
#print axioms JsProof.Test262.MathSqrt.Better
#print axioms JsProof.Test262.MathSqrt.Nearest
#print axioms JsProof.Test262.MathSqrt.separated
#print axioms JsProof.Test262.MathSqrt.Nearest.unique
#print axioms JsProof.Test262.MathSqrt.Above
#print axioms JsProof.Test262.MathSqrt.Under
#print axioms JsProof.Test262.MathSqrt.Adjacent
#print axioms JsProof.Test262.MathSqrt.Adjacent.best
#print axioms JsProof.Test262.MathSqrt.Nearest.adjacent
#print axioms JsProof.Test262.MathSqrt.verify
#print axioms JsProof.Test262.MathSqrt.verify_iff
#print axioms JsProof.Test262.MathSqrt.fits
#print axioms JsProof.Test262.MathSqrt.seek
#print axioms JsProof.Test262.MathSqrt.Bracket
#print axioms JsProof.Test262.MathSqrt.seek_correct
#print axioms JsProof.Test262.MathSqrt.lowRank
#print axioms JsProof.Test262.MathSqrt.finite_top
#print axioms JsProof.Test262.MathSqrt.bracket
#print axioms JsProof.Test262.MathSqrt.Bracket.finite
#print axioms JsProof.Test262.MathSqrt.select
#print axioms JsProof.Test262.MathSqrt.select_adjacent
#print axioms JsProof.Test262.MathSqrt.rank
#print axioms JsProof.Test262.MathSqrt.nearest
#print axioms JsProof.Test262.MathSqrt.verify_rank
#print axioms JsProof.Test262.MathSqrt.Magnitude
#print axioms JsProof.Test262.MathSqrt.root
#print axioms JsProof.Test262.MathSqrt.Exact
#print axioms JsProof.Test262.MathSqrt.rank_zero
#print axioms JsProof.Test262.MathSqrt.positive
#print axioms JsProof.Test262.MathSqrt.exact_iff
#print axioms JsProof.Test262.MathSqrt.check
#print axioms JsProof.Test262.MathSqrt.NonnegativeFinite
#print axioms JsProof.Test262.MathSqrt.checked_finite
#print axioms JsProof.Test262.MathSqrt.check_iff
#print axioms JsProof.Test262.MathSqrt.Literal
#print axioms JsProof.Test262.MathSqrt.Literal.read
#print axioms JsProof.Test262.MathSqrt.Literal.Rounded
#print axioms JsProof.Test262.MathSqrt.Literal.rounded
#print axioms JsProof.Test262.MathSqrt.Row
#print axioms JsProof.Test262.MathSqrt.literal
#print axioms JsProof.Test262.MathSqrt.decode
#print axioms JsProof.Test262.MathSqrt.Row.valid
#print axioms JsProof.Test262.MathSqrt.Row.Correct
#print axioms JsProof.Test262.MathSqrt.Row.valid_iff
#print axioms JsProof.Test262.MathSqrt.Row.Correct.assertion
#print axioms JsProof.Test262.MathSqrt.Program
#print axioms JsProof.Test262.MathSqrt.Memory
#print axioms JsProof.Test262.MathSqrt.box
#print axioms JsProof.Test262.MathSqrt.Row.object
#print axioms JsProof.Test262.MathSqrt.fill
#print axioms JsProof.Test262.MathSqrt.fill_length
#print axioms JsProof.Test262.MathSqrt.fill_keeps
#print axioms JsProof.Test262.MathSqrt.fill_locates
#print axioms JsProof.Test262.MathSqrt.table
#print axioms JsProof.Test262.MathSqrt.DataAt
#print axioms JsProof.Test262.MathSqrt.data_at
#print axioms JsProof.Test262.MathSqrt.table_length
#print axioms JsProof.Test262.MathSqrt.table_index
#print axioms JsProof.Test262.MathSqrt.pair_reads
#print axioms JsProof.Test262.MathSqrt.plusOne
#print axioms JsProof.Test262.MathSqrt.increment
#print axioms JsProof.Test262.MathSqrt.Render
#print axioms JsProof.Test262.MathSqrt.message
#print axioms JsProof.Test262.MathSqrt.same
#print axioms JsProof.Test262.MathSqrt.Call
#print axioms JsProof.Test262.MathSqrt.call
#print axioms JsProof.Test262.MathSqrt.Loop
#print axioms JsProof.Test262.MathSqrt.resume
#print axioms JsProof.Test262.MathSqrt.traversal
#print axioms JsProof.Test262.MathSqrt.opening
#print axioms JsProof.Test262.MathSqrt.loop
#print axioms JsProof.Test262.MathSqrt.entry
#print axioms JsProof.Test262.MathSqrt.assertion
#print axioms JsProof.Test262.MathSqrt.sourceText
#print axioms JsProof.Test262.MathSqrt.Tokens
#print axioms JsProof.Test262.MathSqrt.lines
#print axioms JsProof.Test262.MathSqrt.readRows
#print axioms JsProof.Test262.MathSqrt.readStart
#print axioms JsProof.Test262.MathSqrt.lex
#print axioms JsProof.Test262.MathSqrt.parse
#print axioms JsProof.Test262.MathSqrt.approved
#print axioms JsProof.Test262.MathSqrt.all_iff
#print axioms JsProof.Test262.MathSqrt.Runs
#print axioms JsProof.Test262.MathSqrt.approved_iff
#print axioms JsProof.Test262.MathSqrt.joinText
#print axioms JsProof.Test262.MathSqrt.Spells
#print axioms JsProof.Test262.MathSqrt.append_valid
#print axioms JsProof.Test262.MathSqrt.Tree
#print axioms JsProof.Test262.MathSqrt.leaf
#print axioms JsProof.Test262.MathSqrt.join
#print axioms JsProof.Test262.MathSqrt.Certificate
#print axioms JsProof.Test262.MathSqrt.Certificate.body
#print axioms JsProof.Test262.MathSqrt.Certificate.valid
#print axioms JsProof.Test262.MathSqrt.Pass
#print axioms JsProof.Test262.MathSqrt.verified
#print axioms JsProof.Test262.MathSqrt.Pass.replay
