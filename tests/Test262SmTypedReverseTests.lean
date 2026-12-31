import Test262SmTypedReverse
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmTypedReverse.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved
open JsProof.Test262
open JsProof.Objects
open JsProof.Test262.SmTypedMapped (allowed converted)
def sample (n : Nat) : Datum := .number ((Decimal.ofParts false n (-1)).getD .nan)
example : branch .float16 = .structural := by kernel_rfl
example : branch .float64 = .indexed := by kernel_rfl
example : converted .int16 (sample 1) = .number .posZero := by kernel_rfl
example : decide (converted .float16 (sample 1) = sample 1) = false := by kernel_rfl
example : converted .float64 (sample 1) = sample 1 := by kernel_rfl
example : (Trial.mk (.list [sample 3,sample 2]) (.list [sample 3,sample 2])).check = false := by kernel_rfl
example : allowed (.direct 11) = false := by kernel_rfl
example : ((lex "assert.deepEqual(new constructor([.15]).reverse(),new constructor([.1]));").toOption.bind (trial false)).isSome = false := by kernel_rfl
example : ((lex "assert.deepEqual(new constructor([. 1]).reverse(),new constructor([.1]));").toOption.bind (trial false)).isSome = false := by kernel_rfl
example : ((lex "assert.deepEqual(new constructor([.1e3]).reverse(),new constructor([.1]));").toOption.bind (trial false)).isSome = false := by kernel_rfl

def source := "var otherGlobal=$262.createRealm().global;\nfor (var constructor of anyTypedArrayConstructors) {\n  assert.deepEqual(constructor.prototype.reverse.length,0);\n  assert.deepEqual(new constructor().reverse(),new constructor(0));\n  assert.deepEqual(new constructor(10).reverse(),new constructor(10));\n  assert.deepEqual(new constructor([]).reverse(),new constructor([]));\n  assert.deepEqual(new constructor([3]).reverse(),new constructor([3]));\n  assert.deepEqual(new constructor([.1,.3,.2]).reverse(),new constructor([.2,.3,.1]));\n  assert.deepEqual(new constructor([2,1,3,1]).reverse(),new constructor([1,3,1,2]));\n  assert.deepEqual(new constructor([5,4,3,1,2]).reverse(),new constructor([2,1,3,4,5]));\n  assert.deepEqual(new constructor([0.1,1]).reverse(),new constructor([1,.1]));\n  assert.deepEqual(new constructor([.2]).reverse(),new constructor([.2]));\n  var reverse=otherGlobal[constructor.name].prototype.reverse;\n  assert.deepEqual(reverse.call(new constructor([9,2,4])),new constructor([4,2,9]));\n  var invalidReceivers=[undefined,null,1,false,\"\",Symbol(),[],{},/./,new Proxy(new constructor(),{})];\n  invalidReceivers.forEach(invalidReceiver=>{\n    assert.throws(TypeError,()=>{constructor.prototype.reverse.call(invalidReceiver);},\n      \"Assert that reverse fails if this value is not a TypedArray\");\n  });\n  Object.defineProperty(new constructor([5,2,3]),\"length\",{get(){throw new Error(\"read\");}}).reverse();\n}"
structure SmTypedReverseChunks where
  c0 : SmScanner.Piece
  c1 : SmScanner.Piece
  c2 : SmScanner.Piece
  c3 : SmScanner.Piece
  c4 : SmScanner.Piece
  c5 : SmScanner.Piece
  c6 : SmScanner.Piece
  c7 : SmScanner.Piece
  c8 : SmScanner.Piece
  c9 : SmScanner.Piece
  c10 : SmScanner.Piece
  c11 : SmScanner.Piece
  program : SmTypedReverse.Program
  deriving Lean.ToExpr

elab "smTypedReverseSynthetic%" : term => do
  let body := source
  let .ok ts := SmTypedReverse.lex body | throwError "unsupported SmTypedReverse Script token"
  let some p := SmTypedReverse.parse ts | throwError "invalid SmTypedReverse Script test syntax"
  let mut chars := JsProof.bytes body
  let divide := chars.length > 200
  let mut line := false
  let mut pieces : Array SmScanner.Piece := #[]
  for i in [:12] do
    let start := chars
    let initial := line
    let len := start.length
    let target := len - len / (12-i)
    let mut ticks := 0
    let terminal := i == 11
    if divide || terminal then
      while !chars.isEmpty && (terminal || chars.length > target || chars.head? != some '\n') do
        let c :: cs := chars | throwError "unexpected SM checkpoint"
        let some (q,tail) := SmTypedReverse.piece line c cs | throwError "unsupported SM lexeme"
        chars := tail
        line := q.after
        ticks := ticks + 1
    let boundary := !terminal && chars.head? == some '\n' && divide
    if !boundary && !terminal then
      chars := start
      line := initial
      ticks := 0
    let some (tokens,_,_) := SmScanner.block SmTypedReverse.scheme ticks initial start
      | throwError "invalid SM block"
    let raw := (start.take (len - chars.length)).map (fun c => c.toNat.toUInt8)
    let some text := String.fromUTF8? raw.toByteArray | throwError "invalid SM UTF-8 boundary"
    pieces := pieces.push ⟨text,ticks,line,tokens,boundary⟩
    if boundary then
      chars := chars.tail
      line := true
  let [c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11] := pieces.toList | throwError "incomplete SM partition"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (SmTypedReverseChunks.mk c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 p))

def proposal : SmTypedReverseChunks := smTypedReverseSynthetic%
def body := proposal.c0.before (proposal.c1.before (proposal.c2.before (proposal.c3.before (proposal.c4.before (proposal.c5.before (proposal.c6.before (proposal.c7.before (proposal.c8.before (proposal.c9.before (proposal.c10.before (proposal.c11.text)))))))))))
def tokens := proposal.c0.tokens ++ (proposal.c1.tokens ++ (proposal.c2.tokens ++ (proposal.c3.tokens ++ (proposal.c4.tokens ++ (proposal.c5.tokens ++ (proposal.c6.tokens ++ (proposal.c7.tokens ++ (proposal.c8.tokens ++ (proposal.c9.tokens ++ (proposal.c10.tokens ++ (proposal.c11.tokens)))))))))))


theorem b0 : proposal.c0.Verified SmTypedReverse.scheme false := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b1 : proposal.c1.Verified SmTypedReverse.scheme proposal.c0.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b2 : proposal.c2.Verified SmTypedReverse.scheme proposal.c1.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b3 : proposal.c3.Verified SmTypedReverse.scheme proposal.c2.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b4 : proposal.c4.Verified SmTypedReverse.scheme proposal.c3.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b5 : proposal.c5.Verified SmTypedReverse.scheme proposal.c4.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b6 : proposal.c6.Verified SmTypedReverse.scheme proposal.c5.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b7 : proposal.c7.Verified SmTypedReverse.scheme proposal.c6.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b8 : proposal.c8.Verified SmTypedReverse.scheme proposal.c7.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b9 : proposal.c9.Verified SmTypedReverse.scheme proposal.c8.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b10 : proposal.c10.Verified SmTypedReverse.scheme proposal.c9.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b11 : proposal.c11.Finished SmTypedReverse.scheme proposal.c10.next := by
  unfold SmScanner.Piece.Finished
  kernel_rfl
theorem lexed : SmTypedReverse.lex body = .ok tokens :=
  SmScanner.lexical (SmScanner.Piece.join b0
    (SmScanner.Piece.join b1
    (SmScanner.Piece.join b2
    (SmScanner.Piece.join b3
    (SmScanner.Piece.join b4
    (SmScanner.Piece.join b5
    (SmScanner.Piece.join b6
    (SmScanner.Piece.join b7
    (SmScanner.Piece.join b8
    (SmScanner.Piece.join b9
    (SmScanner.Piece.join b10
    (SmScanner.Piece.endOfInput b11))))))))))))

def inputs : Runtime.Tokens × Program := (tokens,proposal.program)
example : lex source = .ok inputs.1 := by
  have eq : source = body := by kernel_rfl
  rw [eq]; exact lexed
example : parse inputs.1 = some inputs.2 := by kernel_rfl
theorem checked0 : inputs.2.arity = entry.arity := by kernel_rfl
theorem checked1 : inputs.2.calls = exactCalls inputs.2 := by kernel_rfl
theorem checked2 : (atTrial inputs.2 0).check = true := by kernel_rfl
theorem checked3 : (atTrial inputs.2 1).check = true := by kernel_rfl
theorem checked4 : (atTrial inputs.2 2).check = true := by kernel_rfl
theorem checked5 : (atTrial inputs.2 3).check = true := by kernel_rfl
theorem checked6 : (atTrial inputs.2 4).check = true := by kernel_rfl
theorem checked7 : (atTrial inputs.2 5).check = true := by kernel_rfl
theorem checked8 : (atTrial inputs.2 6).check = true := by kernel_rfl
theorem checked9 : (atTrial inputs.2 7).check = true := by kernel_rfl
theorem checked10 : (atTrial inputs.2 8).check = true := by kernel_rfl
theorem checked11 : inputs.2.across.check = true := by kernel_rfl
theorem checked12 : SmTypedMapped.allowed inputs.2.last = true := by kernel_rfl
theorem evaluated : approved inputs.2 = true :=
  assembled checked0 checked1 checked2 checked3 checked4 checked5 checked6 checked7 checked8 checked9 checked10 checked11 checked12
example : approved {inputs.2 with arity:=3} = false := by kernel_rfl
example : approved {inputs.2 with calls:=[]} = false := by kernel_rfl
example : (parse (inputs.1 ++ [⟨.semi,false⟩])).isSome = false := by kernel_rfl


end JsProof.Test262.SmTypedReverse.Tests

#print axioms JsProof.Test262.SmTypedMapped.Arg
#print axioms JsProof.Test262.SmTypedMapped.Arg.raw
#print axioms JsProof.Test262.SmTypedMapped.Arg.mirror
#print axioms JsProof.Test262.SmTypedMapped.Arg.reflected
#print axioms JsProof.Test262.SmTypedMapped.converted
#print axioms JsProof.Test262.SmTypedMapped.accepted
#print axioms JsProof.Test262.SmTypedMapped.Stable
#print axioms JsProof.Test262.SmTypedMapped.accepted_iff
#print axioms JsProof.Test262.SmTypedMapped.collapse
#print axioms JsProof.Test262.SmTypedMapped.Arg.column
#print axioms JsProof.Test262.SmTypedMapped.Arg.length
#print axioms JsProof.Test262.SmTypedMapped.Arg.rev_column
#print axioms JsProof.Test262.SmTypedMapped.allowed
#print axioms JsProof.Test262.SmTypedMapped.Permitted
#print axioms JsProof.Test262.SmTypedMapped.allowed_iff
#print axioms JsProof.Test262.SmTypedMapped.Permitted.prepared
#print axioms JsProof.Test262.SmTypedMapped.stable_cell
#print axioms JsProof.Test262.SmTypedMapped.cells
#print axioms JsProof.Test262.SmTypedMapped.reads
#print axioms JsProof.Test262.SmTypedMapped.copies
#print axioms JsProof.Test262.SmTypedMapped.Began
#print axioms JsProof.Test262.SmTypedMapped.base
#print axioms JsProof.Test262.SmTypedMapped.result
#print axioms JsProof.Test262.SmTypedMapped.AtStart
#print axioms JsProof.Test262.SmTypedMapped.start
#print axioms JsProof.Test262.SmTypedMapped.slot
#print axioms JsProof.Test262.SmTypedMapped.ReadyView
#print axioms JsProof.Test262.SmTypedMapped.ReadyView.length
#print axioms JsProof.Test262.SmTypedMapped.ReadyView.short
#print axioms JsProof.Test262.SmTypedMapped.approve
#print axioms JsProof.Test262.SmTypedMapped.Born
#print axioms JsProof.Test262.SmTypedMapped.ReadyView.born
#print axioms JsProof.Test262.SmTypedReverse.before_end
#print axioms JsProof.Test262.SmTypedReverse.end_at
#print axioms JsProof.Test262.SmTypedReverse.reflected
#print axioms JsProof.Test262.SmTypedReverse.finished
#print axioms JsProof.Test262.SmTypedReverse.Exchange
#print axioms JsProof.Test262.SmTypedReverse.swap
#print axioms JsProof.Test262.SmTypedReverse.Branch
#print axioms JsProof.Test262.SmTypedReverse.branch
#print axioms JsProof.Test262.SmTypedReverse.ValueAt
#print axioms JsProof.Test262.SmTypedReverse.Exposes
#print axioms JsProof.Test262.SmTypedReverse.exposes
#print axioms JsProof.Test262.SmTypedReverse.Structural
#print axioms JsProof.Test262.SmTypedReverse.Compared
#print axioms JsProof.Test262.SmTypedReverse.compare
#print axioms JsProof.Test262.SmTypedReverse.brand
#print axioms JsProof.Test262.SmTypedReverse.EqualAfter
#print axioms JsProof.Test262.SmTypedReverse.equal_after
#print axioms JsProof.Test262.SmTypedReverse.entry
#print axioms JsProof.Test262.SmTypedReverse.method
#print axioms JsProof.Test262.SmTypedReverse.Trial
#print axioms JsProof.Test262.SmTypedReverse.Trial.check
#print axioms JsProof.Test262.SmTypedReverse.CheckedPair
#print axioms JsProof.Test262.SmTypedReverse.checked_iff
#print axioms JsProof.Test262.SmTypedReverse.Entered
#print axioms JsProof.Test262.SmTypedReverse.entered
#print axioms JsProof.Test262.SmTypedReverse.Passed
#print axioms JsProof.Test262.SmTypedReverse.pass
#print axioms JsProof.Test262.SmTypedReverse.Guarded
#print axioms JsProof.Test262.SmTypedReverse.guarded_call
#print axioms JsProof.Test262.SmTypedReverse.Program
#print axioms JsProof.Test262.SmTypedReverse.approved
#print axioms JsProof.Test262.SmTypedReverse.Checks
#print axioms JsProof.Test262.SmTypedReverse.checks_iff
#print axioms JsProof.Test262.SmTypedReverse.Task
#print axioms JsProof.Test262.SmTypedReverse.task
#print axioms JsProof.Test262.SmTypedReverse.Runs
#print axioms JsProof.Test262.SmTypedReverse.approved_iff
#print axioms JsProof.Test262.SmTypedReverse.each
#print axioms JsProof.Test262.SmTypedReverse.piece
#print axioms JsProof.Test262.SmTypedReverse.scheme
#print axioms JsProof.Test262.SmTypedReverse.lex
#print axioms JsProof.Test262.SmTypedReverse.datum
#print axioms JsProof.Test262.SmTypedReverse.fraction
#print axioms JsProof.Test262.SmTypedReverse.constructor
#print axioms JsProof.Test262.SmTypedReverse.assertion
#print axioms JsProof.Test262.SmTypedReverse.trial
#print axioms JsProof.Test262.SmTypedReverse.trials
#print axioms JsProof.Test262.SmTypedReverse.parse
#print axioms JsProof.Test262.SmTypedReverse.select
#print axioms JsProof.Test262.SmTypedReverse.atTrial
#print axioms JsProof.Test262.SmTypedReverse.exactCalls
#print axioms JsProof.Test262.SmTypedReverse.assembled
#print axioms JsProof.Test262.SmTypedReverse.Pass
#print axioms JsProof.Test262.SmTypedReverse.verified
#print axioms JsProof.Test262.SmTypedReverse.Pass.replay
#print axioms JsProof.Test262.SmTypedReverse.Tests.b0
#print axioms JsProof.Test262.SmTypedReverse.Tests.b1
#print axioms JsProof.Test262.SmTypedReverse.Tests.b2
#print axioms JsProof.Test262.SmTypedReverse.Tests.b3
#print axioms JsProof.Test262.SmTypedReverse.Tests.b4
#print axioms JsProof.Test262.SmTypedReverse.Tests.b5
#print axioms JsProof.Test262.SmTypedReverse.Tests.b6
#print axioms JsProof.Test262.SmTypedReverse.Tests.b7
#print axioms JsProof.Test262.SmTypedReverse.Tests.b8
#print axioms JsProof.Test262.SmTypedReverse.Tests.b9
#print axioms JsProof.Test262.SmTypedReverse.Tests.b10
#print axioms JsProof.Test262.SmTypedReverse.Tests.b11
#print axioms JsProof.Test262.SmTypedReverse.Tests.lexed
#print axioms JsProof.Test262.SmTypedReverse.Tests.checked0
#print axioms JsProof.Test262.SmTypedReverse.Tests.checked1
#print axioms JsProof.Test262.SmTypedReverse.Tests.checked2
#print axioms JsProof.Test262.SmTypedReverse.Tests.checked3
#print axioms JsProof.Test262.SmTypedReverse.Tests.checked4
#print axioms JsProof.Test262.SmTypedReverse.Tests.checked5
#print axioms JsProof.Test262.SmTypedReverse.Tests.checked6
#print axioms JsProof.Test262.SmTypedReverse.Tests.checked7
#print axioms JsProof.Test262.SmTypedReverse.Tests.checked8
#print axioms JsProof.Test262.SmTypedReverse.Tests.checked9
#print axioms JsProof.Test262.SmTypedReverse.Tests.checked10
#print axioms JsProof.Test262.SmTypedReverse.Tests.checked11
#print axioms JsProof.Test262.SmTypedReverse.Tests.checked12
#print axioms JsProof.Test262.SmTypedReverse.Tests.evaluated
