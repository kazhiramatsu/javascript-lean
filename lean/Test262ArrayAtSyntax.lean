import ObjectArrayAt
import Test262ArrayIncludes
import Test262ArrayOrderSyntax

/-!
Closed script shapes for relative index calls. All argument expressions
are local literals or a bound object with an observable conversion.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayAt
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take text number Reader)
open IteratorCells (State Memory plain literal)
open IteratorCells.Read (array value)
open IteratorCells.Id (root source control expected repeated arrayCtor arrayProto global)
open Assign (lengthKey indexKey)
open ArrayThis.Read (returned)
open ArrayPrepare.Read (small endRaises)
open Iteration
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open ArrayThis (checkedField checked_get methodId variableSlot)
open ArrayPrepare (functionProto callId)
open Assignments (ascii)

abbrev Tokens := Lex.Tokens
abbrev Parts := List KeyedTable.Read.Atom
def lexAll := IteratorCells.lexAll

inductive Argument where
  | primitive (v : Datum)
  | emptyArray
  | emptyFunction
  | freshSymbol
  | effect
  deriving Repr, Lean.ToExpr

structure Hook where
  start : Nat
  yields : Datum
  deriving Repr, Lean.ToExpr

structure Check where
  argument : Argument
  want : Option Datum
  deriving Repr, Lean.ToExpr

inductive Script where
  | calls (setup : Option Hook) (items : IteratorCells.Elements) (tests : List Check)
      (count : Option Nat)
  | borrowed (receivers : List Datum)
  deriving Repr, Lean.ToExpr

structure Program where
  kind : Text
  body : Script
  deriving Repr, Lean.ToExpr

namespace Read

def path : Parts := [.word "Array",.dot,.word "prototype",.dot,.word "at"]

def throws (ts : Tokens) : Option Tokens := do
  let ⟨.word "=>",_,false⟩::t ← take [.word "assert",.dot,.word "throws",.lp,
    .word "TypeError",.comma,.lp,.rp] ts | none
  take [.lc] t

def borrowed : Reader Datum := fun t => do
  let t ← take (path ++ [.dot,.word "call",.lp]) (← throws t)
  let (v,t) ← value t
  guard (v = .undef ∨ v = .null)
  return (v,← endRaises (← take [.rp] t))

def hook : Reader Hook := fun t => do
  let (n,t) ← small (← take [.word "let",.word "valueOfCallCount",.eq] t)
  let t ← take [.semi,.word "let",.word "index",.eq,.lc,.word "valueOf",.lp,.rp,
    .lc,.word "valueOfCallCount"] t
  let (v,t) ← value (← returned (← ArrayOrder.Read.post "++" t))
  return (⟨n,v⟩,← take [.semi,.rc,.rc,.semi] t)

def argument (bound : Bool) : Reader Argument := fun t => do
  if let some t := take [.word "index"] t then
    guard bound
    return (.effect,t)
  if let some t := take [.lb,.rb] t then return (.emptyArray,t)
  if let some t := take [.word "function",.lp,.rp,.lc,.rc] t then return (.emptyFunction,t)
  if let some t := take [.word "Symbol",.lp,.rp] t then return (.freshSymbol,t)
  let (d,t) ← value t
  return (.primitive d,t)

def atCall (bound : Bool) : Reader Argument := fun t => do
  let (arg,t) ← argument bound (← take [.word "a",.dot,.word "at",.lp] t)
  return (arg,← take [.rp] t)

def check (bound : Bool) : Reader Check := fun t => do
  if let some t := throws t then
    let (arg,t) ← atCall bound t
    return (⟨arg,none⟩,← endRaises t)
  let (arg,t) ← atCall bound (← take same t)
  let (want,t) ← value (← take [.comma] t)
  return (⟨arg,some want⟩,← endAssertion t)

end Read
end JsProof.Test262.ArrayAt
