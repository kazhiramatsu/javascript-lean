import Test262IteratorSearch
import ObjectArrayAt

/-!
Two ways of observing resizable views with Array.prototype.at.
The direct helper does no numeric normalization. Convert is mandatory
in the other helper. The argument conversion resizes in raw bytes.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorAt
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element)
open DataViews (zeros)
open Resizable (Block)
open TypedArrayResize (format)
open IteratorResize (Buffer Region Name Image owner extent)
open IteratorResizeCallback (State Memory emitted cells concrete normalize)
open IteratorStable (Setup Rule Write Mutation Action Engine)
open IteratorRegrow (Views)
open IteratorSearch (Edit start update argument)
open KeyedTable.Read (take datum Reader Atom number)
open IteratorResize.Read (nat name width)
open Assign (lengthKey indexKey)

abbrev Tokens := Lex.Tokens
def lexAll := IteratorLocate.lexAll

structure Shrink where
  initial : Nat
  fixed : Bool
  bytes : Nat
  relative : Number
  wanted : Datum
  deriving Repr, Lean.ToExpr

structure Test where
  view : Name
  relative : Number
  wanted : Datum
  deriving Repr, Lean.ToExpr

abbrev Main := IteratorStable.Module Unit Test

inductive Program where
  | calls (cases : List Shrink)
  | actions (tape : Main)
  deriving Repr, Lean.ToExpr

inductive Piece where
  | helper (normalize : Bool)
  | changed (c : Shrink)
  | setup (s : Setup)
  | write (w : Write)
  | resize (n : Nat)
  | check (t : Test)
  | close
  deriving Repr, Lean.ToExpr

namespace Read

def returned : Tokens → Option Tokens
  | ⟨.word "return",_,_⟩::a::t => if a.line then none else some (a::t)
  | _ => none

def call : List KeyedTable.Read.Atom := [.word "Array",.dot,.word "prototype",.dot,.word "at",.dot,
  .word "call",.lp,.word "ta",.comma,.word "index",.rp,.semi]

def helper : Reader Piece := fun ts => do
  let t ← take [.word "function",.word "ArrayAtHelper",.lp,.word "ta",.comma,
    .word "index",.rp,.lc] ts
  if let some t := returned t then
    return (.helper false,← take [.rc] (← take call t))
  let t ← returned (← take ([.word "const",.word "result",.eq] ++ call) t)
  return (.helper true,← take [.word "Convert",.lp,.word "result",.rp,.semi,.rc] t)

def assertion : Reader Name := fun t => do
  name (← take [.word "assert",.dot,.word "sameValue",.lp,.word "ArrayAtHelper",.lp] t)

def expect : Reader Datum := fun t => do
  let (d,t) ← datum (← take [.rp,.comma] t)
  return (d,← take [.rp,.semi] t)

def query : Reader Piece := fun t => do
  let (view,t) ← assertion t
  let (pos,t) ← number (← take [.comma] t)
  let (d,t) ← expect t
  return (.check ⟨view,pos,d⟩,t)

def changed : Reader Piece := fun t => do
  let (n,t) ← IteratorSearch.Read.bytesFor "ctors" t
  let ((x,fixed),t) ← IteratorSearch.Read.array n t
  let ⟨.word "=>",_,false⟩::t ← take [.word "let",.word "evil",.eq,.lc,
    .word "valueOf",.colon,.lp,.rp] t | none
  let (k,t) ← nat (← take [.lc,.word "rab",.dot,.word "resize",.lp] t)
  let (pos,t) ← number (← returned (← take [.rp,.semi] t))
  let (view,t) ← assertion (← take [.semi,.rc,.rc,.semi] t)
  guard (view = x)
  let (want,t) ← expect (← take [.comma,.word "evil"] t)
  return (.changed ⟨n,fixed,k,pos,want⟩,← take [.rc] t)

def setup : Reader Piece := fun t => do
  let (n,t) ← IteratorSearch.Read.bytesFor "ctors" t
  let (vs,t) ← IteratorRegrow.Read.views t
  let t ← take [.word "let",.word "ta_write",.eq,.word "new",.word "ctor",
    .lp,.word "rab",.rp,.semi] t
  return (.setup ⟨n,vs⟩,t)

def write : Reader Piece := fun t => do
  let (k,t) ← nat (← take [.word "for",.lp,.word "let",.word "i",.eq,.decimal 0,.semi,
    .word "i",.word "<"] t)
  let (r,t) ← IteratorStable.Read.rule (← take [.semi,.word "++",.word "i",.rp,.lc,.word "ta_write",
    .lb,.word "i",.rb,.eq,.word "MayNeedBigInt",.lp,.word "ta_write",.comma] t)
  return (.write ⟨0,some k,r⟩,← take [.rp,.semi,.rc] t)

def resize : Reader Piece := fun t => do
  let (k,t) ← width (← take [.word "rab",.dot,.word "resize",.lp] t)
  return (.resize k,← take [.rp,.semi] t)

end Read
end JsProof.Test262.IteratorAt
