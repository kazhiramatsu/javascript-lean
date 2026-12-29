import Test262TypedSetRetryRead

/-!
The helper passes only the constructor into the lexical scope.
The callback creates two distinct length-tracking views. Both
resizes are inside try blocks. Only successful attempts assign a
fresh expected array. The set call is outside the catch.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetSameResize
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrayFamily (Family)
open ByteConversions (Column)
open KeyedTable.Read (take text word datum Reader)
open TypedCallback.Read (binding)
open TypedSetRetry.Read (implemented declare family finish)
open IteratorResize.Read (nat)
open Assignments (ascii)

abbrev Tokens := Lex.Tokens
def lexAll := TypedSetRetry.lexAll

structure Attempt where
  count : Nat
  expected : Column
  deriving Repr, Lean.ToExpr

structure Program where
  family : Family
  count : Nat
  maximum : Nat
  fallback : Column
  initial : Column
  first : Attempt
  last : Attempt
  deriving Repr, Lean.ToExpr

namespace Read

def construct (name : String) (t : Tokens) : Option Tokens := do
  take [.word "new",.word "TA",.lp,.word "ab",.rp,.semi] (← take (binding name) t)

def column (t : Tokens) : Option (Column × Tokens) := do
  let (xs,t) ← TypedSetGate.Read.literal 11 (← take [.lb] t)
  return (xs,← take [.semi] t)

def writes : Nat → Nat → Reader Column
  | 0,_,t => some ([],t)
  | n+1,i,t => do
    let (value,t) ← datum (← take [.word "source",.lb,.decimal i,.rb,.eq] t)
    let (xs,t) ← writes n (i+1) (← take [.semi] t)
    return (value::xs,t)

def assertion (name : String) (t : Tokens) : Option Tokens := do
  let t ← take [.word "target",.dot,.word "set",.lp,.word "source",.rp,.semi] t
  let t ← take [.word "assert",.lp,.word "compareArray",.lp,.word "target",.comma] t
  take [.word "expected",.rp,.comma,.str (ascii name),.rp,.semi] t

def attempt (label : String) : Reader Attempt := fun t => do
  let t ← take [.word "try",.lc,.word "ab",.dot,.word "resize",.lp] t
  let (count,t) ← nat (← take [.word "BPE",.word "*"] t)
  let (expected,t) ← column (← take [.rp,.semi,.word "expected",.eq] t)
  let t ← take [.rc,.word "catch",.lp,.word "_",.rp,.lc,.rc] t
  return (⟨count,expected⟩,← assertion label t)

end Read

def parse (t : Tokens) : Option Program := do
  let t ← implemented "ArrayBuffer" "resize" "implements ArrayBuffer.prototype.resize" t
  let (f,t) ← family t
  let ((n,m),t) ← declare (← take [.word "function",.lp,.word "TA",.rp,.lc] t)
  guard (n ≤ 10)
  let t ← Read.construct "target" (← Read.construct "source" t)
  let (fallback,t) ← Read.column (← take (binding "expected") t)
  let (initial,t) ← Read.writes n 0 t
  let (first,t) ← Read.attempt "following grow" t
  let (last,t) ← Read.attempt "following shrink" t
  let [] ← finish t | none
  return ⟨f,n,m,fallback,initial,first,last⟩
end JsProof.Test262.TypedSetSameResize
