import Test262TypedRABFillRead

/-!
Track the originally asserted length, the return of the value hook,
the grow request and each post-fill assertion independently. Each
read includes the original typed array binding and literal index.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABFillOne
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take)
open IteratorResize.Read (nat)
abbrev Tokens := Lex.Tokens
def lexAll := IteratorSearch.lexAll

structure Program where
  initial : Nat
  maximum : Nat
  changed : Nat
  value : Nat
  oldLength : Nat
  oldZero : Nat
  newLength : Nat
  expected : List Nat
  deriving Repr, Lean.ToExpr

namespace Read

def assertion (t : Tokens) : Option Tokens :=
  take [.word "assert",.dot,.word "sameValue",.lp,.word "ta"] t

def expect : Reader Nat := fun t => do
  let (x,t) ← nat (← take [.comma] t)
  return (x,← take [.rp,.semi] t)

def length : Reader Nat := fun t => do
  expect (← take [.dot,.word "length"] (← assertion t))

def value (i : Nat) : Reader Nat := fun t => do
  expect (← take [.lb,.decimal i,.rb] (← assertion t))

def values (i : Nat) : Nat → Tokens → Option (List Nat)
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    let (x,t) ← value i t
    return x::(← values (i+1) n t)

end Read

def parse (t : Tokens) : Option Program := do
  let t ← take [.word "let",.word "rab",.eq,.word "new",.word "ArrayBuffer",.lp] t
  let (n,t) ← nat t
  let (m,t) ← nat (← take [.comma,.lc,.word "maxByteLength",.colon] t)
  let t ← take [.rc,.rp,.semi,.word "let",.word "ta",.eq,.word "new",
    .word "Int8Array",.lp,.word "rab",.rp,.semi] t
  let t ← take [.word "let",.word "value",.eq,.lc,.word "valueOf",.lp,.rp,.lc] t
  let (k,t) ← nat (← take [.word "rab",.dot,.word "resize",.lp] t)
  let ⟨.decimal x,_,false⟩::t ← take [.rp,.semi,.word "return"] t | none
  guard (x ≤ 4096)
  let (before,t) ← Read.length (← take [.semi,.rc,.rc,.semi] t)
  let (cell,t) ← Read.value 0 t
  let t ← take [.word "ta",.dot,.word "fill",.lp,.word "value",.rp,.semi] t
  let (after,t) ← Read.length t
  return ⟨n,m,k,x,before,cell,after,← Read.values 0 8 t⟩
end JsProof.Test262.TypedRABFillOne
