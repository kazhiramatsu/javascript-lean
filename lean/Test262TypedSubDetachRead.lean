import Test262TypedCallbackSyntax

/-!
Read the source view, the species assertions and both numeric bounds
separately. KeyedScan rejects line breaks after restricted keywords.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSubDetach
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take)
open TypedCallback (Parts)
open TypedCallback.Read (nat binding finish same family)
open Assignments (ascii)

abbrev Tokens := Lex.Tokens
def lexAll := TypedCallback.lexAll

structure Program where
  first : Nat
  last : Nat
  scale : Nat
  expected : Nat
  deriving Repr, Lean.ToExpr

namespace Read

def width := take [.word "TA",.dot,.word "BYTES_PER_ELEMENT"]
def multiplied (t : Tokens) := do width (← take [.word "*"] t)
def typed : Parts := [.word "new",.word "TA",.lp]

def source (t : Tokens) : Option Tokens := do
  let (.numeric,t) ← family t | none
  let t ← take [.word "makeCtorArg",.lp,.decimal 2] (← take (binding "ab") t)
  let t ← take [.rp,.semi] (← multiplied t)
  let t ← take [.word "ab",.comma] (← take typed (← take (binding "ta") t))
  let t ← take [.comma,.decimal 1,.rp,.semi] (← width t)
  take [.decimal 0,.rp,.semi] (← take typed (← take (binding "result") t))

def species : Reader (Nat × Nat) := fun t => do
  let t ← take [.word "ta",.dot,.word "constructor",.eq,.lc,.lb,.word "Symbol",
    .dot,.word "species",.rb,.colon,.word "function",.lp,.word "buffer",.comma,
    .word "byteOffset",.comma,.word "length",.rp,.lc] t
  let t ← finish (← take [.word "buffer",.comma,.word "ab"] (← take same t))
  let (k,t) ← nat (← take [.word "byteOffset",.comma] (← take same t))
  let (n,t) ← nat (← take [.word "length",.comma] (← take same (← finish (← multiplied t))))
  return ((k,n),← take [.word "return",.word "result",.semi,.rc,.rc,.semi] (← finish t))

def detach : Reader Nat := fun t => do
  let t ← take [.lc,.word "valueOf",.lp,.rp,.lc,.word "$DETACHBUFFER",.lp,
    .word "ab",.rp,.semi,.word "return"] (← take (binding "end") t)
  let (n,t) ← nat t
  return (n,← take [.semi,.rc,.rc,.semi] t)

def exit : Parts := [.rc,.comma,.word "null",.comma,.lb,.str (ascii "arraybuffer"),.rb,
  .comma,.lb,.str (ascii "immutable"),.rb,.rp,.semi]

end Read

def parse (t : Tokens) : Option Program := do
  let ((k,n),t) ← Read.species (← Read.source t)
  let (last,t) ← Read.detach t
  let (first,t) ← nat (← take [.word "ta",.dot,.word "subarray",.lp] (← take same t))
  let t ← finish (← take [.comma,.word "end",.rp,.comma,.word "result"] t)
  let [] ← take Read.exit t | none
  return ⟨first,last,k,n⟩
end JsProof.Test262.TypedSubDetach
