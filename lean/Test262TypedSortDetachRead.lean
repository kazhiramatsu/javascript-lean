import Test262TypedCallbackSyntax
import Test262IteratorStreamSyntax

/-!
Recognize a count-constructed numeric typed array, the captured buffer and flag,
a comparison returning an object with an exotic primitive hook, and the flag assertion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSortDetach
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open TypedArrayFamily (Family Factory Features Visits)
open ByteConversions (Column)

open KeyedTable.Read (take)
open TypedCallback.Read (family binding finish same nat)
open Assignments (ascii)

abbrev Tokens := Lex.Tokens
def lexAll := IteratorStream.lexAll

structure Program where
  count : Nat
  expecting : Bool
  deriving Repr, Lean.ToExpr

def compareBody (t : Tokens) : Option Tokens := do
  let t ← take [.word "ta",.dot,.word "sort",.lp,.word "function",.lp,
    .word "a",.comma,.word "b",.rp,.lc] t
  let t ← take [.word "$DETACHBUFFER",.lp,.word "ab",.rp,.semi,.word "return"] t
  let ⟨.lc,_,false⟩::t := t | none
  let t ← take [.lb,.word "Symbol",.dot,.word "toPrimitive",.rb,.lp,.rp,.lc] t
  take [.word "called",.eq,.word "true",.semi,.rc,.rc,.semi,.rc,.rp,.semi] t

def parse (t : Tokens) : Option Program := do
  let (.numeric,t) ← family t | none
  let t ← take [.word "new",.word "TA",.lp,.word "makeCtorArg",.lp] (← take (binding "ta") t)
  let (n,t) ← nat t
  let t ← take (binding "ab") (← take [.rp,.rp,.semi] t)
  let t ← take (binding "called") (← take [.word "ta",.dot,.word "buffer",.semi] t)
  let t ← compareBody (← take [.word "false",.semi] t)
  let ⟨.word y,_,_⟩::t ← take same t | none
  guard (y = "true" ∨ y = "false")
  let t ← finish (← take [.comma,.word "called"] t)
  let [] ← take [.rc,.comma,.word "null",.comma,.word "null",.comma,.lb,
    .str (ascii "immutable"),.rb,.rp,.semi] t | none
  return ⟨n,decide (y = "true")⟩
end JsProof.Test262.TypedSortDetach
