import Test262AtomicRevalidateRun

/-!
The callback assigns valueOf to the supplied index function. Each following operand is a string. The final arguments select the eight integer constructors and the sole passthrough factory.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicRevalidate
open Objects.TypedArrays (Element View Witness)
open Objects.DataViews (Format Span Bytes zeros)
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number)
open AtomicAccess (Target Request Location Fault Read)
open AtomicCell (Step Call Log)
open TypedArrayResize (format reallocate ZeroBlock)
open TypedArrayStates (bufferId)
open TypedArraySetup (Extent)

open AsyncFromSync (take)
abbrev lex := AtomicAccess.lex

def args : Nat → Read (List Text)
  | 0,_ => none
  | _+1,⟨.rp,_⟩::t => some ([],t)
  | fuel+1,⟨.comma,_⟩::⟨.str x,_⟩::t => do
    let (tail,t) ← args fuel t
    pure (x :: tail,t)
  | _+1,_ => none

def readProgram : Read Program := fun t => do
  let t ← take [.word "testWithTypedArrayConstructors",.lp,.word "function"] t
  let t ← take [.lp,.word "TA",.rp,.lc] t
  let t ← take [.word "testAtomicsIndexRevalidation",.lp,.word "TA",.comma] t
  let t ← take [.word "function",.lp,.word "view",.comma,.word "makeIndex",.rp,.lc] t
  let t ← take [.word "Atomics",.dot] t
  let ⟨.word key,_⟩::t := t | none
  let op ← AtomicAccess.opName key
  let t ← take [.lp,.word "view",.comma,.lc,.word "valueOf",.colon] t
  let (actual,t) ← args 3 (← take [.word "makeIndex",.rc] t)
  let t ← take [.semi,.rc,.rp,.semi,.rc,.comma] t
  let t ← take [.word "nonClampedIntArrayConstructors",.dot,.word "concat"] t
  let t ← take [.lp,.word "bigIntArrayConstructors",.rp] t
  let t ← AtomicAccess.passOnly t
  pure (⟨op,actual⟩,t)

def parse (ts : Tokens) : Option Program := do
  let (p,[]) ← readProgram ts | none
  pure p

theorem consumed (ok : parse ts = some p) : readProgram ts = some (p,[]) := by
  obtain ⟨⟨_,tail⟩,read,done⟩ := unpack ok
  cases tail <;> cases done
  exact read

end JsProof.Test262.AtomicRevalidate
