import Test262AtomicStoreViewsSyntax

/-!
Number scripts end with the complete local ToInteger declaration. BigInt scripts use the unshadowed intrinsic. Every array is dense and nonempty.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicStoreViews
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number)
open AtomicAccess (Read)
open Objects.TypedArrays (Element View Witness Fixed)
open Objects.DataViews (Bytes Span Format residue)
open TypedArrayResize (format)
open AtomicCell (Scalar Step Reply Record Transfer Serial lane)

open Values (Datum)
open AtomicViews (Instruction Accessed History Visits span comparison)

open AsyncFromSync (take)

def toInteger (ts : Tokens) := do
  let t ← take [.word "function",.word "ToInteger",.lp,.word "v",.rp,.lc] ts
  let t ← take [.word "v",.eq,.plus,.word "v",.semi] t
  let t ← take [.word "if",.lp,.word "isNaN",.lp,.word "v",.rp,.rp,.lc] t
  let t ← take [.number 0,.semi,.rc] (← returning t)
  let t ← take [.word "if",.lp,.word "v",.word "==",.number 0,.word "||",.bang] t
  let t ← take [.word "isFinite",.lp,.word "v",.rp,.rp,.lc] t
  let t ← take [.word "v",.semi,.rc] (← returning t)
  let t ← take [.word "if",.lp,.word "v",.word "<",.number 0,.rp,.lc] t
  let t ← take [.minus,.word "Math",.dot,.word "floor",.lp] (← returning t)
  let t ← take [.word "Math",.dot,.word "abs",.lp,.word "v",.rp,.rp,.semi,.rc] t
  take [.word "Math",.dot,.word "floor",.lp,.word "v",.rp,.semi,.rc] (← returning t)

def readProgram : Read Program := fun ts => do
  let (big,t) ← AtomicViews.fixture ts
  let t ← take [.word "const",.word "values",.eq,.lb] t
  let (xs,t) ← array (t.length+1) t
  guard (xs.length ≤ 4294967295)
  let (b,t) ← body big (← loopStart t)
  let (boundary,t) ← AtomicViews.endLoop t
  let t ← AtomicViews.finish big t
  let t ← if big then some t else toInteger t
  pure (⟨b,xs,boundary⟩,t)

def parse (ts : Tokens) : Option Program := do
  let (p,[]) ← readProgram ts | none
  pure p

theorem consumed (ok : parse ts = some p) : readProgram ts = some (p,[]) := by
  obtain ⟨⟨_,tail⟩,read,done⟩ := unpack ok
  cases tail <;> cases done
  exact read

end JsProof.Test262.AtomicStoreViews
