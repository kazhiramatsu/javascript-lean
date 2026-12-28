import ObjectArrayApply
import Test262ArrayConcatCreate

/-!
Read a base class with a bare Array.apply expression statement. An
explicit return from the constructor would have a different meaning.
Keep the assertion operands separate from the actual call arguments.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayConcatClass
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
open ArrayConcatCreate (protoKey resolved Resolved resolved_ok)
open Arguments.Apply (callArray Called)

abbrev Tokens := Lex.Tokens
abbrev Parts := List KeyedTable.Read.Atom
def lexAll := IteratorCells.lexAll

structure Program where
  name : String
  actuals : List Datum
  items : List Datum
  wantsInstance : Bool
  expected : List Datum
  deriving Repr, DecidableEq, Lean.ToExpr

namespace Read

def declaration : Reader String := fun t => do
  let (x,t) ← word (← take [.word "class"] t)
  guard (x = "NonArray" ∨ x = "Fresh" ∨ x = "Box")
  let t ← take [.lc,.word "constructor",.lp,.rp,.lc,.word "Array",.dot,.word "apply",.lp,
    .word "this",.comma,.word "arguments",.rp,.semi,.rc,.rc] t
  return (x,t)

def arguments : Reader (List Datum) := fun t => do
  if let some t := take [.rp] t then return ([],t)
  ArrayConcatItems.Read.values .rp 10 t

def rest (last : KeyedTable.Read.Atom) : Reader (List Datum) := fun t => do
  if let some t := take [last] t then return ([],t)
  ArrayConcatItems.Read.values last 10 (← take [.comma] t)

end Read

def parse (t : Tokens) : Option Program := do
  let (name,t) ← Read.declaration t
  let (actual,t) ← Read.arguments (← take (binding "obj" ++ [.word "new",.word name,.lp]) t)
  let (items,t) ← Read.rest .rp (← take ([.semi] ++ binding "result" ++
    ArrayConcatCreate.Read.call ++ [.word "obj"]) t)
  let t ← endAssertion (← take ([.semi] ++ same ++ [.word "Array",.comma,.word "result",
    .dot,.word "constructor"]) t)
  let (goal,t) ← bool (← take (same ++ [.word "result",.word "instanceof",.word name,.comma]) t)
  let (values,t) ← Read.rest .rb (← take (ArrayCopy.Read.compare ++
    [.word "result",.comma,.lb,.word "obj"]) (← endAssertion t))
  let [] ← endAssertion t | none
  return ⟨name,actual,items,goal,values⟩
end JsProof.Test262.ArrayConcatClass
