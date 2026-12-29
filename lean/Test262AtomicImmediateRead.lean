import Test262AtomicImmediateSyntax

/-!
Only a final pair of destructuring assertions or direct value reads can
finish a positive Script. A pending response fails the run check.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicImmediate
open Objects.TypedArrays (Element Fixed Witness)
open Objects.DataViews (Format Span Bytes zeros)
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number)
open AtomicAccess (Read)
open AtomicWaitGate (Layout)
open AtomicCell (Scalar)

open AsyncFromSync (take)

abbrev lex := AtomicAccess.lex

def pair (l : Layout) : Read Probe := fun t => do
  let t ← take [.word "let",.lc,.word "async",.comma,.word "value",.rc,.eq] t
  let (q,t) ← query l t
  let t ← take [.word "async",.comma] (← same (← take [.semi] t))
  let (bit,t) ← match t with
    | ⟨.word "false",_⟩::more => some (false,more)
    | ⟨.word "true",_⟩::more => some (true,more)
    | _ => none
  let msg := ascii ("The value of `async` is " ++ toString bit)
  let t ← take [.comma,.str msg,.rp,.semi] t
  let (a,t) ← answer "`value`" (← take [.word "value",.comma] (← same t))
  pure (⟨q,some bit,a⟩,t)

def readProgram : Read Program := fun t => do
  let (e,t) ← header t
  let (probes,t) ← match t with
    | ⟨.word "let",_⟩::_ => do
      let (p,more) ← pair e.layout t
      pure ([p],more)
    | _ => directList e.layout (t.length+1) t
  pure (⟨e,probes⟩,t)

def parse (ts : Tokens) : Option Program := do
  let (p,[]) ← readProgram ts | none
  pure p

theorem consumed (ok : parse ts = some p) : readProgram ts = some (p,[]) := by
  obtain ⟨⟨_,tail⟩,read,done⟩ := unpack ok
  cases tail <;> cases done
  exact read

end JsProof.Test262.AtomicImmediate
