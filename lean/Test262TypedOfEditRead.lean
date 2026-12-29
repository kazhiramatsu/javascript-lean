import Test262TypedFromEditResult

/-!
The serialized lexical goal is a single synchronous Script. Decimal
fields use the bounded natural-number reader. Both return productions
need a no-LineTerminator check. Indexed assertions must be consecutive
and cover the entire observed length.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedOfEdit
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Capacity)
open TypedStaticEdit (Image Painted Edited fresh)
open TypedArrays.Static (Context Runs run End Ops)
open TypedArrays.Species (number)
open KeyedTable.Read (take Reader)
open TypedCallback (Parts)
open IteratorResize.Read (nat)
open Assign (indexKey)
open TypedStaticGate (ordinary)
open TypedStaticGate.Id (ctor typed ofFn)
open TypedFromEdit (Memory State Config Event emit unsupported saved)

abbrev Tokens := Lex.Tokens
def lexAll := IteratorStable.lexAll

structure Effect where
  size : Nat
  value : Nat
  deriving Repr, Lean.ToExpr

structure Program where
  start : Nat
  maximum : Nat
  first : Effect
  second : Effect
  third : Nat
  before : List Nat
  after : List Nat
  deriving Repr, Lean.ToExpr

namespace Read

def effect (label : String) : Reader Effect := fun t => do
  let (n,t) ← nat (← take [.word "let",.word label,.eq,.lc,.word "valueOf",.lp,.rp,.lc,
    .word "rab",.dot,.word "resize",.lp] t)
  let t ← take [.rp,.semi,.word "return"] t
  let ⟨_,_,false⟩ :: _ := t | none
  let (v,t) ← nat t
  return (⟨n,v⟩,← take [.semi,.rc,.rc,.semi] t)

def check : Parts := [.word "assert",.dot,.word "sameValue",.lp]
def cells : Nat → List Nat → Reader (List Nat)
  | 0,acc,t => some (acc.reverse,t)
  | n+1,acc,t => do
    let (v,t) ← nat (← take (check ++
      [.word "ta",.lb,.decimal acc.length,.rb,.comma]) t)
    cells n (v::acc) (← take [.rp,.semi] t)

def inspect : Reader (List Nat) := fun t => do
  let (n,t) ← nat (← take (check ++ [.word "ta",.dot,.word "length",.comma]) t)
  guard (n ≤ 10)
  cells n [] (← take [.rp,.semi] t)

def invoke : Reader Nat := fun t => do
  let ⟨.word "ta",_,false⟩ :: t ← take [.word "let",.word "result",.eq,.word "Int8Array",
    .dot,.word "of",.dot,.word "call",.lp,.word "function",.lp,.rp,.lc,.word "return"] t | none
  let (v,t) ← nat (← take [.semi,.rc,.comma,.word "one",.comma,.word "two",.comma] t)
  return (v,← take ([.rp,.semi] ++ check ++ [.word "result",.comma,.word "ta",.rp,.semi]) t)
end Read

def parse (t : Tokens) : Option Program := do
  let (n,t) ← nat (← take [.word "let",.word "rab",.eq,.word "new",.word "ArrayBuffer",.lp] t)
  let (m,t) ← nat (← take [.comma,.lc,.word "maxByteLength",.colon] t)
  let t ← take [.rc,.rp,.semi,.word "let",.word "ta",.eq,.word "new",.word "Int8Array",
    .lp,.word "rab",.rp,.semi] t
  let (a,t) ← Read.effect "one" t
  let (b,t) ← Read.effect "two" t
  let (x,t) ← Read.inspect t
  let (c,t) ← Read.invoke t
  let (y,[]) ← Read.inspect t | none
  return ⟨n,m,a,b,c,x,y⟩
end JsProof.Test262.TypedOfEdit
