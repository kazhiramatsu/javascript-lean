import Test262SmTypedSpecies
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmTypedSpecies.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved
open JsProof.Test262
open JsProof.Objects

def source := "for(var constructor of typedArrayConstructors){var undefConstructor=new constructor(3);\nundefConstructor.constructor=undefined;\nassert.deepEqual(undefConstructor.slice(2),new constructor(1));\nassert.throws(TypeError,()=>{var strConstructor=new constructor;\nstrConstructor.constructor='not callable';\nstrConstructor.slice(9);\n},'wrong constructor');\nvar mathConstructor=new constructor(4);\nmathConstructor.constructor=Math.sin;\nassert.deepEqual(mathConstructor.slice(0),new constructor(4));\nvar undefSpecies=new constructor(2);\nundefSpecies.constructor={[Symbol.species]:undefined};\nassert.deepEqual(undefSpecies.slice(0),new constructor(2));\nvar nullSpecies=new constructor(6);\nnullSpecies.constructor={[Symbol.species]:null};\nassert.deepEqual(nullSpecies.slice(1),new constructor(5));\nfor(var constructor2 of typedArrayConstructors){var modifiedConstructor=new constructor(3);\nmodifiedConstructor.constructor=constructor2;\nassert.deepEqual(modifiedConstructor.slice(1),new constructor2(2));\nvar modifiedSpecies=new constructor(4);\nmodifiedSpecies.constructor={[Symbol.species]:constructor2};\nassert.deepEqual(modifiedSpecies.slice(1),new constructor2(3));\n}assert.throws(TypeError,()=>{var strSpecies=new constructor;\nstrSpecies.constructor={[Symbol.species]:'bad'};\nstrSpecies.slice(9);\n});\n}"
structure SmTypedSpeciesChunks where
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
  program : SmTypedSpecies.Program
  deriving Lean.ToExpr

elab "smTypedSpeciesSynthetic%" : term => do
  let body := source
  let .ok ts := SmTypedSpecies.lex body | throwError "unsupported SmTypedSpecies Script token"
  let some p := SmTypedSpecies.parse ts | throwError "invalid SmTypedSpecies Script test syntax"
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
        let some (q,tail) := SmTypedSpecies.piece line c cs | throwError "unsupported SM lexeme"
        chars := tail
        line := q.after
        ticks := ticks + 1
    let boundary := !terminal && chars.head? == some '\n' && divide
    if !boundary && !terminal then
      chars := start
      line := initial
      ticks := 0
    let some (tokens,_,_) := SmScanner.block SmTypedSpecies.scheme ticks initial start
      | throwError "invalid SM block"
    let raw := (start.take (len - chars.length)).map (fun c => c.toNat.toUInt8)
    let some text := String.fromUTF8? raw.toByteArray | throwError "invalid SM UTF-8 boundary"
    pieces := pieces.push ⟨text,ticks,line,tokens,boundary⟩
    if boundary then
      chars := chars.tail
      line := true
  let [c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11] := pieces.toList | throwError "incomplete SM partition"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (SmTypedSpeciesChunks.mk c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 p))

def proposal : SmTypedSpeciesChunks := smTypedSpeciesSynthetic%
def body := proposal.c0.before (proposal.c1.before (proposal.c2.before (proposal.c3.before (proposal.c4.before (proposal.c5.before (proposal.c6.before (proposal.c7.before (proposal.c8.before (proposal.c9.before (proposal.c10.before (proposal.c11.text)))))))))))
def tokens := proposal.c0.tokens ++ (proposal.c1.tokens ++ (proposal.c2.tokens ++ (proposal.c3.tokens ++ (proposal.c4.tokens ++ (proposal.c5.tokens ++ (proposal.c6.tokens ++ (proposal.c7.tokens ++ (proposal.c8.tokens ++ (proposal.c9.tokens ++ (proposal.c10.tokens ++ (proposal.c11.tokens)))))))))))


theorem b0 : proposal.c0.Verified SmTypedSpecies.scheme false := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b1 : proposal.c1.Verified SmTypedSpecies.scheme proposal.c0.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b2 : proposal.c2.Verified SmTypedSpecies.scheme proposal.c1.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b3 : proposal.c3.Verified SmTypedSpecies.scheme proposal.c2.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b4 : proposal.c4.Verified SmTypedSpecies.scheme proposal.c3.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b5 : proposal.c5.Verified SmTypedSpecies.scheme proposal.c4.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b6 : proposal.c6.Verified SmTypedSpecies.scheme proposal.c5.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b7 : proposal.c7.Verified SmTypedSpecies.scheme proposal.c6.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b8 : proposal.c8.Verified SmTypedSpecies.scheme proposal.c7.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b9 : proposal.c9.Verified SmTypedSpecies.scheme proposal.c8.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b10 : proposal.c10.Verified SmTypedSpecies.scheme proposal.c9.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b11 : proposal.c11.Finished SmTypedSpecies.scheme proposal.c10.next := by
  unfold SmScanner.Piece.Finished
  kernel_rfl
theorem lexed : SmTypedSpecies.lex body = .ok tokens :=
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
example : approved inputs.2 = true := by kernel_rfl
example : approved {inputs.2 with direct:={inputs.2.direct with expected:=1}} = false := by kernel_rfl
example : (Slice.mk 2 3 0).approved = false := by kernel_rfl
example : (Binding.chosen false false).choice = .normal 12 := by kernel_rfl
example : (Binding.bad true [48]).choice = .typeError := by kernel_rfl
example : (after (.chosen true false)).extra.calls = [] := by kernel_rfl
example : (after (.chosen false false)).extra.calls = [⟨15,.object 12,[]⟩] := by kernel_rfl
example : (parse (inputs.1 ++ [⟨.semi,false⟩])).isSome = false := by kernel_rfl
example : inspect "for(var constructor of anyTypedArrayConstructors){" = none := by kernel_rfl
example : inspect "for(var constructor of typedArrayConstructors){var undefConstructor=new constructor(2);undefConstructor.constructor=null;" = none := by kernel_rfl

end JsProof.Test262.SmTypedSpecies.Tests

#print axioms JsProof.Test262.SmTypedSpecies.Binding
#print axioms JsProof.Test262.SmTypedSpecies.intrinsic
#print axioms JsProof.Test262.SmTypedSpecies.Binding.box
#print axioms JsProof.Test262.SmTypedSpecies.Binding.value
#print axioms JsProof.Test262.SmTypedSpecies.Binding.alternate
#print axioms JsProof.Test262.SmTypedSpecies.Binding.ctor
#print axioms JsProof.Test262.SmTypedSpecies.Binding.proto
#print axioms JsProof.Test262.SmTypedSpecies.Binding.choice
#print axioms JsProof.Test262.SmTypedSpecies.classNode
#print axioms JsProof.Test262.SmTypedSpecies.realm
#print axioms JsProof.Test262.SmTypedSpecies.holder
#print axioms JsProof.Test262.SmTypedSpecies.setup
#print axioms JsProof.Test262.SmTypedSpecies.assigned
#print axioms JsProof.Test262.SmTypedSpecies.after
#print axioms JsProof.Test262.SmTypedSpecies.trace
#print axioms JsProof.Test262.SmTypedSpecies.output
#print axioms JsProof.Test262.SmTypedSpecies.ending
#print axioms JsProof.Test262.SmTypedSpecies.Installed
#print axioms JsProof.Test262.SmTypedSpecies.installed
#print axioms JsProof.Test262.SmTypedSpecies.Reads
#print axioms JsProof.Test262.SmTypedSpecies.observed
#print axioms JsProof.Test262.SmTypedSpecies.math_fallback
#print axioms JsProof.Test262.SmTypedSpecies.getter_observable
#print axioms JsProof.Test262.SmTypedSpecies.src
#print axioms JsProof.Test262.SmTypedSpecies.length
#print axioms JsProof.Test262.SmTypedSpecies.ops
#print axioms JsProof.Test262.SmTypedSpecies.separate
#print axioms JsProof.Test262.SmTypedSpecies.produced
#print axioms JsProof.Test262.SmTypedSpecies.rejected
#print axioms JsProof.Test262.SmTypedSpecies.invoked
#print axioms JsProof.Test262.SmTypedSpecies.query
#print axioms JsProof.Test262.SmTypedSpecies.sub
#print axioms JsProof.Test262.SmTypedSpecies.converted
#print axioms JsProof.Test262.SmTypedSpecies.Cycle
#print axioms JsProof.Test262.SmTypedSpecies.cast
#print axioms JsProof.Test262.SmTypedSpecies.zeros_fit
#print axioms JsProof.Test262.SmTypedSpecies.read_zero
#print axioms JsProof.Test262.SmTypedSpecies.Transfer
#print axioms JsProof.Test262.SmTypedSpecies.Delivered
#print axioms JsProof.Test262.SmTypedSpecies.delivery
#print axioms JsProof.Test262.SmTypedSpecies.exposes
#print axioms JsProof.Test262.SmTypedSpecies.comparison
#print axioms JsProof.Test262.SmTypedSpecies.compared
#print axioms JsProof.Test262.SmTypedSpecies.no_alias
#print axioms JsProof.Test262.SmTypedSpecies.piece
#print axioms JsProof.Test262.SmTypedSpecies.scheme
#print axioms JsProof.Test262.SmTypedSpecies.lex
#print axioms JsProof.Test262.SmTypedSpecies.Slice
#print axioms JsProof.Test262.SmTypedSpecies.Fault
#print axioms JsProof.Test262.SmTypedSpecies.Program
#print axioms JsProof.Test262.SmTypedSpecies.constructor
#print axioms JsProof.Test262.SmTypedSpecies.box
#print axioms JsProof.Test262.SmTypedSpecies.positive
#print axioms JsProof.Test262.SmTypedSpecies.negative
#print axioms JsProof.Test262.SmTypedSpecies.loop
#print axioms JsProof.Test262.SmTypedSpecies.parse
#print axioms JsProof.Test262.SmTypedSpecies.Exact
#print axioms JsProof.Test262.SmTypedSpecies.bounds
#print axioms JsProof.Test262.SmTypedSpecies.Slice.span
#print axioms JsProof.Test262.SmTypedSpecies.Slice.approved
#print axioms JsProof.Test262.SmTypedSpecies.Bounded
#print axioms JsProof.Test262.SmTypedSpecies.bounded_iff
#print axioms JsProof.Test262.SmTypedSpecies.Slice.range
#print axioms JsProof.Test262.SmTypedSpecies.InstalledFor
#print axioms JsProof.Test262.SmTypedSpecies.before
#print axioms JsProof.Test262.SmTypedSpecies.Fault.approved
#print axioms JsProof.Test262.SmTypedSpecies.Raises
#print axioms JsProof.Test262.SmTypedSpecies.raises
#print axioms JsProof.Test262.SmTypedSpecies.Sliced
#print axioms JsProof.Test262.SmTypedSpecies.success
#print axioms JsProof.Test262.SmTypedSpecies.named
#print axioms JsProof.Test262.SmTypedSpecies.selection_exact
#print axioms JsProof.Test262.SmTypedSpecies.chosen
#print axioms JsProof.Test262.SmTypedSpecies.Row
#print axioms JsProof.Test262.SmTypedSpecies.approved
#print axioms JsProof.Test262.SmTypedSpecies.Runs
#print axioms JsProof.Test262.SmTypedSpecies.approved_iff
#print axioms JsProof.Test262.SmTypedSpecies.Pass
#print axioms JsProof.Test262.SmTypedSpecies.verified
#print axioms JsProof.Test262.SmTypedSpecies.Pass.replay
#print axioms JsProof.Test262.SmTypedSpecies.Tests.b0
#print axioms JsProof.Test262.SmTypedSpecies.Tests.b1
#print axioms JsProof.Test262.SmTypedSpecies.Tests.b2
#print axioms JsProof.Test262.SmTypedSpecies.Tests.b3
#print axioms JsProof.Test262.SmTypedSpecies.Tests.b4
#print axioms JsProof.Test262.SmTypedSpecies.Tests.b5
#print axioms JsProof.Test262.SmTypedSpecies.Tests.b6
#print axioms JsProof.Test262.SmTypedSpecies.Tests.b7
#print axioms JsProof.Test262.SmTypedSpecies.Tests.b8
#print axioms JsProof.Test262.SmTypedSpecies.Tests.b9
#print axioms JsProof.Test262.SmTypedSpecies.Tests.b10
#print axioms JsProof.Test262.SmTypedSpecies.Tests.b11
#print axioms JsProof.Test262.SmTypedSpecies.Tests.lexed
