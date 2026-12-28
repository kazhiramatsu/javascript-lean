import Test262ArrayBorrow
import ObjectArraySliceOverflow

/-!
Array-like objects with large numeric bounds, getter-only length and
both getter and setter. Keep all source writes and observe each counter.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayCut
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
open IteratorMutate (setValue assigned)
open Assignments (ascii)

open ArrayCopy (boolProto)
open ArrayAt.Read (series)
open IteratorCells.Id (numberProto stringProto)

open ArrayEdge.Read (throwing)
open IteratorMutate (increment increased)

abbrev Tokens := Lex.Tokens
abbrev Parts := List KeyedTable.Read.Atom
abbrev Reply := Outcome State V
def lexAll := IteratorCells.lexAll

structure Slice where
  first : Nat × Datum
  second : Nat × Datum
  size : Nat
  start : Nat
  stop : Nat
  deriving Repr, Lean.ToExpr

structure Insert where
  start : Nat
  count : Nat
  value : Datum
  deriving Repr, Lean.ToExpr

structure Trace where
  gets : Nat
  sets : Nat
  size : Datum
  wantGet : Datum
  wantSet : Datum
  wantValue : Datum
  deriving Repr, Lean.ToExpr

inductive Program where
  | large (s : Slice)
  | insert (c : Insert)
  | trace (c : Trace)
  deriving Repr, Lean.ToExpr

namespace Read

def assign : Reader (Nat × Datum) := fun t => do
  let (i,t) ← small (← take [.word "obj",.lb] t)
  let (v,t) ← value (← take [.rb,.eq] t)
  return ((i,v),← take [.semi] t)

def method (x : String) : Parts :=
  [.word "Array",.dot,.word "prototype",.dot,.word x]

def slice (t : Tokens) : Option Program := do
  let ⟨.word "=>",_,false⟩::t ← take [.word "assert",.dot,.word "throws",.lp,
    .word "RangeError",.comma,.lp,.rp] t | none
  let t ← take ([.lc] ++ binding "obj" ++ [.lc,.rc,.semi,.word "obj",.dot,.word "slice",
    .eq] ++ method "slice" ++ [.semi]) t
  let (first,t) ← assign t
  let (second,t) ← assign t
  let (n,t) ← small (← take [.word "obj",.dot,.word "length",.eq] t)
  let (start,t) ← small (← take [.semi,.word "obj",.dot,.word "slice",.lp] t)
  let (stop,t) ← small (← take [.comma] t)
  let [] ← endRaises (← take [.rp] t) | none
  return .large ⟨first,second,n,start,stop⟩

def getter : Parts := [.lc,.word "get",.word "length",.lp,.rp,.lc]

def insert (t : Tokens) : Option Program := do
  let t ← returned (← take (binding "a" ++ getter) t)
  let t ← take ([.decimal 0,.semi,.rc,.comma,.word "splice",.colon] ++ method "splice" ++
    [.rc,.semi,.word "try",.lc,.word "a",.dot,.word "splice",.lp]) t
  let (start,t) ← small t
  let (count,t) ← small (← take [.comma] t)
  let (v,t) ← value (← take [.comma] t)
  let t ← throwing (← take [.rp,.semi] t)
  let (_,t) ← text (← take [.word "new",.word "Test262Error",.lp] t)
  let t ← throwing (← take [.rp,.semi,.rc,.word "catch",.lp,.word "e",.rp,.lc,
    .word "if",.lp,.bang,.lp,.word "e",.word "instanceof",.word "TypeError",
    .rp,.rp,.lc] t)
  let [] ← take [.word "e",.semi,.rc,.rc] t | none
  return .insert ⟨start,count,v⟩

end Read
end JsProof.Test262.ArrayCut
