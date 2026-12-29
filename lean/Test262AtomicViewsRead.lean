import Test262AtomicViewsSyntax

/-!
The callback obtains the index object once. It fills the view, stores through
Atomics, and passes the same object to the checked atomic operation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicViews
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number)
open AtomicAccess (Read)
open Objects.TypedArrays (Element View Witness Fixed)
open Objects.DataViews (Bytes Span Format residue)
open TypedArrayResize (format)
open AtomicCell (Scalar Step Reply Record Transfer Serial lane)

open AsyncFromSync (take)

def indexedStep : Read Step := fun t => do
  let (op,t) ← method t
  callStep op (← take [.word "Idx"] t)

def endLoop : Read Boundary := fun t => do
  let t ← take [.word "testWithAtomicsInBoundsIndices",.lp,.word "function",.lp] t
  let t ← take [.word "IdxGen",.rp,.lc,.word "let",.word "Idx",.eq] t
  let t ← take [.word "IdxGen",.lp,.word "view",.rp,.semi] t
  let (clear,t) ← scalar (← take [.word "view",.dot,.word "fill",.lp] t)
  let (.write true stored,t) ← indexedStep (← take [.rp,.semi] t) | none
  let (step,t) ← indexedStep (← same (← take [.semi] t))
  let (.literal expected msg,t) ← expectation t | none
  pure (⟨clear,stored,step,expected,msg⟩,← take [.rc,.rp,.semi] t)

def readProgram : Read Program := fun t => do
  let (big,t) ← fixture t
  let (code,t) ← front (t.length+1) t
  guard (code.any Instruction.assertion)
  let (b,t) ← endLoop t
  pure (⟨big,code,b⟩,← finish big t)

def parse (ts : Tokens) : Option Program := do
  let (p,[]) ← readProgram ts | none
  pure p

theorem consumed (ok : parse ts = some p) : readProgram ts = some (p,[]) := by
  obtain ⟨⟨_,tail⟩,read,done⟩ := unpack ok
  cases tail <;> cases done
  exact read

end JsProof.Test262.AtomicViews
