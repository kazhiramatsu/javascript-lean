import Test262ArrayBorrowSyntax

/-!
Parse each complete assertion. Prototype effects are confined to length and
numeric properties. A RangeError requires an expression-bodied arrow.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayBorrow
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

namespace Read

def address : Reader Address := fun t => do
  let t ← take [.word "Boolean",.dot,.word "prototype"] t
  if let some t := take [.dot,.word "length"] t then return (.length,t)
  let (n,t) ← small (← take [.lb] t)
  return (.index n,← take [.rb] t)

def copying : Reader (Bool × ArrayCopy.Call) := fun t => do
  let (m,t) ← ArrayCopy.Read.delegate t
  guard (m = .replaced)
  let (b,t) ← bool t
  let (c,t) ← ArrayCopy.Read.finish m true t
  return ((b,c),t)

def action : Reader Action := fun t => do
  if let some t := take [.word "delete"] t then
    let (k,t) ← address t
    return (.delete k,← take [.semi] t)
  if let some (k,t) := address t then
    let (v,t) ← value (← take [.eq] t)
    return (.write k v,← take [.semi] t)
  if let some t := take ArrayCopy.Read.compare t then
    let ((b,c),t) ← copying t
    let (want,t) ← ArrayCopy.Read.expect t
    return (.copy b c (some want),t)
  let ⟨.word "=>",_,false⟩::t ← take [.word "assert",.dot,.word "throws",.lp,
    .word "RangeError",.comma,.lp,.rp] t | none
  let ((b,c),t) ← copying t
  return (.copy b c none,← endAssertion t)

end Read

def parse (ts : Tokens) : Option Program := do
  if let some (xs,[]) := series Read.edit ts then return .ends xs
  if let some (xs,[]) := series Read.sort ts then return .sort xs
  let (xs,[]) ← ArrayIncludes.Read.several Read.action 29 ts | none
  return .booleans xs
end JsProof.Test262.ArrayBorrow
