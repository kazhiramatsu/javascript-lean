import ObjectIteratorIndexedView
import Test262TypedArraySetup
import Test262IteratorIndexedSyntax

/-!
Read a complete mutable testTypedArray callback. The callback can
vary its constructor size, local counter and observed SameValue. Both
arrows and the postfix increment retain the no-LineTerminator rule.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorDetach
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element Capacity Witness)
open TypedArrayFamily (Family Factory Features Visits visits_iff)
open TypedArrayStates (Layout targetId target bufferId)
open TypedArraySetup (Request Built Detached factories tracks)
open KeyedTable.Read (take number datum)


abbrev Tokens := Lex.Tokens
def lexAll := IteratorIndexed.lexAll

structure Program where
  count : Nat
  initial : Number
  expected : Datum
  deriving Repr, Lean.ToExpr

def parse (t : Tokens) : Option Program := do
  let t ← take [.word "testWithAllTypedArrayConstructors",.lp,.lp,.word "TA",.comma,
    .word "makeCtorArg",.rp,.arrow,.lc,.word "var",.word "typedArray",.eq,
    .word "new",.word "TA",.lp,.word "makeCtorArg",.lp] t
  let ⟨.decimal n,_,_⟩ :: t := t | none
  let (initial,t) ← number (← take [.rp,.rp,.semi,.word "var",.word "i",.eq] t)
  let t ← take [.semi,.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma,
    .lp,.rp,.arrow,.lc,.word "for",.lp,.word "let",.word "key",.word "of",
    .word "typedArray",.dot,.word "keys",.lp,.rp,.rp,.lc,.word "$DETACHBUFFER",.lp,
    .word "typedArray",.dot,.word "buffer",.rp,.semi,.word "i"] t
  let (expected,t) ← datum (← take [.semi,.rc,.rc,.rp,.semi,.word "assert",.dot,
    .word "sameValue",.lp,.word "i",.comma] (← KeyedScan.postfixInc t))
  let [] ← take [.rp,.semi,.rc,.comma,.word "null",.comma,.word "null",.comma,.lb,
    .str (Assignments.ascii "immutable"),.rb,.rp,.semi] t | none
  return ⟨n,initial,expected⟩

def Program.request (p : Program) := Request.via p.count
end JsProof.Test262.IteratorDetach
