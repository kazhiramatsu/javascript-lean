import Test262ErmUse
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.ErmUse.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example : ((lex "function TestNil(){let stack=new DisposableStack();const disposable={value:7,[Symbol.asyncDispose]:null,};stack.use(disposable);};assert.throws(TypeError,()=>TestNil(),\"case\");").toOption.bind Decode.invalid).isSome = false := by kernel_rfl
example : ((lex "function TestEarly(){let stack=new DisposableStack();stack.dispose();stack.use(stack);};assert.throws(ReferenceError,()=>TestEarly(),\"case\");").toOption.bind Decode.missing).isSome = false := by kernel_rfl
example : ((lex "function TestEarly(){let stack=new DisposableStack();stack.dispose();stack.use(disposable);};assert.throws(ReferenceError,() \n=>TestEarly(),\"case\");").toOption.bind Decode.missing).isSome = false := by kernel_rfl
example : (reference "disposable" ["disposable"] ErmSync.realm).isSome = false := by kernel_rfl
example : (around ⟨2,3,[3,2]⟩ .undef ErmSync.realm).isSome = false := by kernel_rfl
example : (logged ⟨⟨4,5⟩,[5,5]⟩ true ErmSync.realm).isSome = false := by kernel_rfl

-- Keep this program as a single input. Split lexical reduction at
-- eight checked boundaries, and check decoding and evaluation separately.
def synthetic : String := "let valuesWithNull=[];(function TestvaluesWithNull(){let stack=new DisposableStack();valuesWithNull.push(2);stack.use(null);valuesWithNull.push(3);})();assert.compareArray(valuesWithNull,[2,3]);\nlet valuesWithUndefined=[];(function TestvaluesWithUndefined(){let stack=new DisposableStack();valuesWithUndefined.push(2);stack.use(undefined);valuesWithUndefined.push(3);})();assert.compareArray(valuesWithUndefined,[2,3]);\nfunction TestPrimitive(){let stack=new DisposableStack();stack.use(5);};assert.throws(TypeError,()=>TestPrimitive(),\"case\");\nlet valuesNormal=[];(function TestvaluesNormal(){let stack=new DisposableStack();const disposable={value:8,[Symbol.dispose](){valuesNormal.push(6);}};stack.use(disposable);stack.dispose();})();assert.compareArray(valuesNormal,[6]);\nfunction TestNil(){let stack=new DisposableStack();const disposable={value:7,[Symbol.dispose]:null,};stack.use(disposable);};assert.throws(TypeError,()=>TestNil(),\"case\");\nfunction TestUndefined(){let stack=new DisposableStack();const disposable={value:7,[Symbol.dispose]:undefined,};stack.use(disposable);};assert.throws(TypeError,()=>TestUndefined(),\"case\");\nfunction TestNumber(){let stack=new DisposableStack();const disposable={value:7,[Symbol.dispose]:123,};stack.use(disposable);};assert.throws(TypeError,()=>TestNumber(),\"case\");\nlet valuesWithTwiceDisposal=[];(function TestvaluesWithTwiceDisposal(){let stack=new DisposableStack();const disposable={value:8,[Symbol.dispose](){valuesWithTwiceDisposal.push(6);}};stack.use(disposable);stack.dispose();stack.dispose();})();assert.compareArray(valuesWithTwiceDisposal,[6]);\nfunction TestEarly(){let stack=new DisposableStack();stack.dispose();stack.use(disposable);};assert.throws(ReferenceError,()=>TestEarly(),\"case\");\nfunction TestFresh(){{let stack=new DisposableStack();const disposable={value:6,[Symbol.dispose](){throw new Test262Error(\"callback\");}};stack.use(disposable);stack.dispose();}};assert.throws(Test262Error,()=>TestFresh(),\"monitor\");\nlet firstDisposeError=new Test262Error(\"one\");let secondDisposeError=new Test262Error(\"two\");function TestTwo(){{let stack=new DisposableStack();const firstDisposable={value:6,[Symbol.dispose](){throw firstDisposeError;}};const secondDisposable={value:6,[Symbol.dispose](){throw secondDisposeError;}};stack.use(firstDisposable);stack.use(secondDisposable);stack.dispose();}};assert.throws(SuppressedError,()=>TestTwo(),\"monitor\");function RunTestTwo(){try{TestTwo();}catch(error){assert(error instanceof SuppressedError,\"check\");assert.sameValue(error.error,firstDisposeError,\"now\");assert.sameValue(error.suppressed,secondDisposeError,\"prior\");}}RunTestTwo();"


structure ErmUseChunks where
  c0 : FunctionAlias.Chunk.Piece
  c1 : FunctionAlias.Chunk.Piece
  c2 : FunctionAlias.Chunk.Piece
  c3 : FunctionAlias.Chunk.Piece
  c4 : FunctionAlias.Chunk.Piece
  c5 : FunctionAlias.Chunk.Piece
  c6 : FunctionAlias.Chunk.Piece
  c7 : FunctionAlias.Chunk.Piece
  program : ErmUse.Program
  deriving Lean.ToExpr

elab "ermUseSynthetic%" : term => do
  let body := synthetic
  let .ok ts := FunctionAlias.lex body | throwError "unsupported ErmUse Script token"
  let some p := ErmUse.parse ts | throwError "invalid ErmUse Script test syntax"
  let mut chars := JsProof.bytes body
  let divide := chars.length > 200
  let mut line := false
  let mut pieces : Array FunctionAlias.Chunk.Piece := #[]
  for i in [:8] do
    let start := chars
    let initial := line
    let len := start.length
    let target := len - len / (8-i)
    let mut ticks := 0
    let terminal := i == 7
    if divide || terminal then
      while !chars.isEmpty && (terminal || chars.length > target || chars.head? != some '\n') do
        let c :: cs := chars | throwError "unexpected Alias checkpoint"
        let some (q,tail) := FunctionAlias.piece line c cs | throwError "unsupported Alias lexeme"
        chars := tail
        line := q.after
        ticks := ticks + 1
    let boundary := !terminal && chars.head? == some '\n' && divide
    if !boundary && !terminal then
      chars := start
      line := initial
      ticks := 0
    let some (tokens,_,_) := FunctionAlias.Chunk.block ticks initial start
      | throwError "invalid Alias block"
    let raw := (start.take (len - chars.length)).map (fun c => c.toNat.toUInt8)
    let some text := String.fromUTF8? raw.toByteArray | throwError "invalid Alias UTF-8 boundary"
    pieces := pieces.push ⟨text,ticks,line,tokens,boundary⟩
    if boundary then
      chars := chars.tail
      line := true
  let [c0,c1,c2,c3,c4,c5,c6,c7] := pieces.toList | throwError "incomplete Alias partition"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ErmUseChunks.mk c0 c1 c2 c3 c4 c5 c6 c7 p))

def proposal : ErmUseChunks := ermUseSynthetic%
def body := proposal.c0.before (proposal.c1.before (proposal.c2.before (proposal.c3.before (proposal.c4.before (proposal.c5.before (proposal.c6.before (proposal.c7.text)))))))
def tokens := proposal.c0.tokens ++ (proposal.c1.tokens ++ (proposal.c2.tokens ++ (proposal.c3.tokens ++ (proposal.c4.tokens ++ (proposal.c5.tokens ++ (proposal.c6.tokens ++ (proposal.c7.tokens)))))))

theorem same : synthetic = body := by kernel_rfl
theorem b0 : proposal.c0.Verified false := by
  unfold FunctionAlias.Chunk.Piece.Verified
  kernel_rfl
theorem b1 : proposal.c1.Verified proposal.c0.next := by
  unfold FunctionAlias.Chunk.Piece.Verified
  kernel_rfl
theorem b2 : proposal.c2.Verified proposal.c1.next := by
  unfold FunctionAlias.Chunk.Piece.Verified
  kernel_rfl
theorem b3 : proposal.c3.Verified proposal.c2.next := by
  unfold FunctionAlias.Chunk.Piece.Verified
  kernel_rfl
theorem b4 : proposal.c4.Verified proposal.c3.next := by
  unfold FunctionAlias.Chunk.Piece.Verified
  kernel_rfl
theorem b5 : proposal.c5.Verified proposal.c4.next := by
  unfold FunctionAlias.Chunk.Piece.Verified
  kernel_rfl
theorem b6 : proposal.c6.Verified proposal.c5.next := by
  unfold FunctionAlias.Chunk.Piece.Verified
  kernel_rfl
theorem b7 : proposal.c7.Finished proposal.c6.next := by
  unfold FunctionAlias.Chunk.Piece.Finished
  kernel_rfl
theorem lexed : FunctionAlias.lex body = .ok tokens :=
  FunctionAlias.Chunk.lexical (FunctionAlias.Chunk.Piece.join b0
    (FunctionAlias.Chunk.Piece.join b1
    (FunctionAlias.Chunk.Piece.join b2
    (FunctionAlias.Chunk.Piece.join b3
    (FunctionAlias.Chunk.Piece.join b4
    (FunctionAlias.Chunk.Piece.join b5
    (FunctionAlias.Chunk.Piece.join b6
    (FunctionAlias.Chunk.Piece.endOfInput b7))))))))
theorem parsed : ErmUse.parse tokens = some proposal.program := by kernel_rfl
theorem evaluated : ErmUse.approved proposal.program = true := by kernel_rfl

theorem accepted : inspect synthetic = some true := by
  rw [same]
  unfold inspect ErmUse.lex
  rw [lexed]
  change (ErmUse.parse tokens).map approved = some true
  rw [parsed]
  exact congrArg some evaluated
#print axioms JsProof.Test262.ErmUse.Tests.accepted

end JsProof.Test262.ErmUse.Tests

#print axioms JsProof.Test262.ErmUse.lex
#print axioms JsProof.Test262.ErmUse.Around
#print axioms JsProof.Test262.ErmUse.Logged
#print axioms JsProof.Test262.ErmUse.Invalid
#print axioms JsProof.Test262.ErmUse.Program
#print axioms JsProof.Test262.ErmUse.enter
#print axioms JsProof.Test262.ErmUse.entered
#print axioms JsProof.Test262.ErmUse.around
#print axioms JsProof.Test262.ErmUse.Around.Passed
#print axioms JsProof.Test262.ErmUse.ignored
#print axioms JsProof.Test262.ErmUse.Logged.ops
#print axioms JsProof.Test262.ErmUse.logged
#print axioms JsProof.Test262.ErmUse.Logged.Passed
#print axioms JsProof.Test262.ErmUse.pushed
#print axioms JsProof.Test262.ErmUse.Invalid.literal
#print axioms JsProof.Test262.ErmUse.prepare
#print axioms JsProof.Test262.ErmUse.prepared
#print axioms JsProof.Test262.ErmUse.invalid
#print axioms JsProof.Test262.ErmUse.Invalid.Refused
#print axioms JsProof.Test262.ErmUse.refused
#print axioms JsProof.Test262.ErmUse.reference
#print axioms JsProof.Test262.ErmUse.BeforeCall
#print axioms JsProof.Test262.ErmUse.before_call
#print axioms JsProof.Test262.ErmUse.operations
#print axioms JsProof.Test262.ErmUse.one
#print axioms JsProof.Test262.ErmUse.One
#print axioms JsProof.Test262.ErmUse.single
#print axioms JsProof.Test262.ErmUse.run
#print axioms JsProof.Test262.ErmUse.Execution
#print axioms JsProof.Test262.ErmUse.executed
#print axioms JsProof.Test262.ErmUse.Runs
#print axioms JsProof.Test262.ErmUse.approved
#print axioms JsProof.Test262.ErmUse.approved_iff
#print axioms JsProof.Test262.ErmUse.Decode.around
#print axioms JsProof.Test262.ErmUse.Decode.logged
#print axioms JsProof.Test262.ErmUse.Decode.primitive
#print axioms JsProof.Test262.ErmUse.Decode.invalid
#print axioms JsProof.Test262.ErmUse.Decode.missing
#print axioms JsProof.Test262.ErmUse.Decode.program
#print axioms JsProof.Test262.ErmUse.parse
#print axioms JsProof.Test262.ErmUse.Pass
#print axioms JsProof.Test262.ErmUse.verified
#print axioms JsProof.Test262.ErmUse.Pass.replay
