import Test262ArrayFlatTypedSyntax

/-!
Read ordinary element records, a fixed view, a throwing length getter and
an indexed getter returning the receiver through its outer binding.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayFlatTyped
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

open Compound.ArithmeticNumber (sum product)
open ArrayFlat (Term Reads Reply)
open ArrayFlatSpecies.Read (arrayTerm)
open ArrayAt.Read (series)
open IteratorBuild.Read (equal)
open IteratorMutate (increment)

open ArrayFlatLike (enter entered Entered request engine mapped observe observed Observed)

namespace Read

open ArrayFlatLike.Read (identity stringError call)

def shown : Reader Text := fun t => do
  let t ← take [.comma,.word "toString",.lp,.rp,.lc] t
  let (s,t) ← text (← returned t)
  return (s,← take [.semi,.rc,.rc,.semi] t)

def different (name : String) (t : Tokens) : Option Tokens := do
  endAssertion (← take [.word "assert",.dot,.word "notSameValue",.lp,
    .word "actual",.comma,.word name] t)

def ref : Reader Ref := fun t => do
  if let some u := take [.word "obj1"] t then return (.first,u)
  if let some u := take [.word "obj2"] t then return (.typed,u)
  if let some u := take [.word "obj3"] t then return (.last,u)
  return (.self,← take [.word "arrLike"] t)

def triple : Parts := [.word "obj1",.comma,.word "obj2",.comma,.word "obj3"]
def comparison := ArrayCopy.Read.compare ++ [.word "actual",.comma]

def nested (ts : Tokens) : Option Program := do
  let t ← identity "fn" ts
  let (size,t) ← small (← take (binding "obj1" ++ [.lc,.word "length",.colon]) t)
  let (s,t) ← text (← take [.comma,.decimal 0,.colon] t)
  let (s1,t) ← shown t
  let (data,t) ← input (← take (binding "obj2") t)
  let (msg,t) ← stringError (← take (binding "obj3" ++ [.lc,.word "get",.word "length",
    .lp,.rp,.lc]) t)
  let (s3,t) ← shown t
  let t ← take (binding "arr" ++ [.lb] ++ triple ++ [.rb,.semi] ++ binding "actual" ++
    [.word "arr",.dot,.word "flatMap",.lp,.word "fn",.rp,.semi] ++ comparison ++ [.word "arr"]) t
  let t ← different "arr" (← endAssertion t)
  let (count,t) ← small (← take (binding "arrLike" ++ [.lc,.word "length",.colon]) t)
  let t ← take [.comma,.decimal 0,.colon,.word "obj1",.comma,.decimal 1,.colon,.word "obj2",
    .comma,.decimal 2,.colon,.word "obj3",.comma,.word "get",.decimal 3,.lp,.rp,.lc] t
  let t ← take [.word "arrLike",.rc] (← returned t)
  let (s4,t) ← shown t
  let t ← take ([.word "actual",.eq] ++ call "arrLike" "fn" ++ [.semi] ++ comparison ++ [.lb]) t
  let (want,t) ← seq ref 12 t
  let t ← different "arrLike" (← endAssertion t)
  let [] ← equal [.word "Object",.dot,.word "getPrototypeOf",.lp,.word "actual",.rp]
    [.word "Array",.dot,.word "prototype"] t | none
  return .nested ⟨size,s,s1,data,msg,s3,count,s4,want⟩

end Read

def parse (t : Tokens) := Read.direct t <|> Read.nested t
end JsProof.Test262.ArrayFlatTyped
