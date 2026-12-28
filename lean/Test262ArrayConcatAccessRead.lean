import ObjectArrayConcatOrder
import Test262ArrayConcatItems

/-!
Two independent getter definitions with user-supplied labels. The
first spread getter belongs to the empty receiver. After rebinding the
log, the second spread getter belongs to the ordinary object argument.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayConcatAccess
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text number Reader)
open IteratorCells (State Memory plain literal Elements)
open IteratorCells.Read (binding value array)
open IteratorCells.Id (root source control expected repeated arrayCtor arrayProto global)
open Assign (lengthKey indexKey)
open ArrayThis.Read (returned bool endLine)
open ArrayPrepare.Read (small raises endRaises)
open Iteration
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open ArrayThis (checkedField checked_get methodId variableSlot)
open ArrayPrepare (functionProto callId rangeProto freshError exception)
open ArrayEdge (pushId push)
open IteratorCells.Id (objectCtor)
open Assignments (ascii)
open ArrayEdge.Read (throwing)
open IteratorMutate (setValue assigned)
open ArrayConcatItems (spread spreadKey symbolCtor methodKey Reads defineId)
open ArrayConcatItems (arguments)

abbrev Tokens := Lex.Tokens
abbrev Parts := List KeyedTable.Read.Atom
def lexAll := IteratorCells.lexAll

structure Names where
  constructorLabel : Text
  symbolLabel : Text
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Site where
  | receiver (v : Datum) (expected : Datum)
  | argument
  deriving Repr, DecidableEq, Lean.ToExpr

structure Check where
  site : Site
  expected : Names
  deriving Repr, DecidableEq, Lean.ToExpr

structure Program where
  labels : Names
  input : Datum
  output : Datum
  before : Names
  after : Names
  deriving Repr, DecidableEq, Lean.ToExpr

namespace Read

def reset : Parts := [.word "calls",.eq,.lb,.rb,.semi]
def fn (x : String) := binding x ++ [.lc,.word "get",.colon,.word "function",.lp,
  .rp,.lc,.word "calls",.dot,.word "push",.lp]

def descriptor (t : Tokens) : Option Tokens := do
  let t ← take [.rc,.comma,.word "configurable",.colon,.word "true"] t
  take [.rc,.semi] ((take [.comma] t).getD t)

def labels : Reader Names := fun t => do
  let (ctor,t) ← text (← take (fn "descConstructor") t)
  let t ← returned (← take [.rp,.semi] t)
  let t ← descriptor (← take [.word "Array",.semi] t)
  let (symbol,t) ← text (← take (fn "descSpreadable") t)
  let t ← descriptor (← take [.rp,.semi] t)
  return (⟨ctor,symbol⟩,t)

def define (x : String) : Parts :=
  [.word "Object",.dot,.word "defineProperty",.lp,.word x,.comma]

def install (x spread : String) :=
  define x ++ [.str (ascii "constructor"),.comma,.word "descConstructor",.rp,.semi] ++
  define spread ++ [.word "Symbol",.dot,.word "isConcatSpreadable",.comma,
    .word "descSpreadable",.rp,.semi]

def invoke (x : String) :=
  ArrayCopy.Read.compare ++ [.word x,.dot,.word "concat",.lp]

def trace : Reader Names := fun t => do
  let (a,t) ← text (← take (ArrayCopy.Read.compare ++ [.word "calls",.comma,.lb]) t)
  let (b,t) ← text (← take [.comma] t)
  return (⟨a,b⟩,← endAssertion (← take [.rb] t))

end Read

def parse (t : Tokens) : Option Program := do
  let (labels,t) ← Read.labels (← take (.word "var"::Read.reset) t)
  let t ← take (binding "arr1" ++ [.lb,.rb,.semi] ++ Read.install "arr1" "arr1" ++
    Read.invoke "arr1") t
  let (v,t) ← value t
  let (want,t) ← value (← take [.rp,.comma,.lb] t)
  let (before,t) ← Read.trace (← endAssertion (← take [.rb] t))
  let t ← take (Read.reset ++ binding "arr2" ++ [.lb,.rb,.semi] ++
    binding "arg" ++ [.lc,.rc,.semi] ++ Read.install "arr2" "arg" ++ Read.invoke "arr2" ++
    [.word "arg",.rp,.comma,.lb,.word "arg",.rb]) t
  let (after,[]) ← Read.trace (← endAssertion t) | none
  return ⟨labels,v,want,before,after⟩
end JsProof.Test262.ArrayConcatAccess
