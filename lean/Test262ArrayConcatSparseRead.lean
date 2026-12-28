import Test262ArrayConcatItems
import ObjectArrayConcatSparse
import ObjectArrayConcatOrder

/-!
Read both calls, the whole object literal, symbol assignment, expected
literal elements and one-argument Array construction. The source name is
closed over the retained global binding.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayConcatSparse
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
open ArrayConcat.Sparse (free)


abbrev Tokens := Lex.Tokens
abbrev Parts := List KeyedTable.Read.Atom
def lexAll := IteratorCells.lexAll

structure Program where
  initialSize : Nat
  values : List Datum
  updated : Nat
  expectedSize : Nat
  deriving Repr, DecidableEq, Lean.ToExpr

namespace Read

def spread : Parts := [.word "obj",.lb,.word "Symbol",.dot,.word "isConcatSpreadable",
  .rb,.eq,.word "true",.semi]

def concat (t : Tokens) : Option Tokens := do
  let t ← take [.comma,.lb,.rb,.dot,.word "concat",.lp,.word "obj",.rp] t
  endAssertion t

end Read

def parse (t : Tokens) : Option Program := do
  let (n,t) ← small (← take (binding "obj" ++ [.lc,.word "length",.colon]) t)
  let (xs,t) ← ArrayConcatItems.Read.values .rb 13 (← take
    ([.rc,.semi] ++ Read.spread ++ ArrayCopy.Read.compare ++ [.lb]) t)
  let (m,t) ← small (← take [.word "obj",.dot,.word "length",.eq] (← Read.concat t))
  let (expect,t) ← small (← take ([.semi] ++ ArrayCopy.Read.compare ++
    [.word "new",.word "Array",.lp]) t)
  let [] ← Read.concat (← take [.rp] t) | none
  return ⟨n,xs,m,expect⟩
end JsProof.Test262.ArrayConcatSparse
