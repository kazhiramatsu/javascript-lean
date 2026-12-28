import Test262ArrayCopyOrderSyntax

/-!
Calls on two independent receivers must be separated by replacement of
the observed order array. The second call may replace the result binding
only if the first introduced it.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayCopyOrder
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

open ArrayCopy (Call normal Produced range resolved method compare)

namespace Read
open ArrayCopy.Read (delegate finish compare expect direct)

def property (log : Option String) : Reader Property := fun t => do
  if let some t := take [.word "length",.colon] t then
    let (n,t) ← small t
    return (.length n,t)
  if let some t := take [.word "get"] t then
    let (i,t) ← small t
    let (g,t) ← getter log false false (← take [.lp,.rp,.lc] t)
    return (.observe i g,t)
  let (i,t) ← small t
  let (v,t) ← value (← take [.colon] t)
  return (.entry i v,t)

def properties (log : Option String) : Nat → Reader (List Property)
  | 0,_ => none
  | n+1,t => do
    if let some t := take [.rc] t then return ([],t)
    let (p,t) ← property log t
    if let some t := take [.rc] t then return ([p],t)
    let (rest,t) ← properties log n (← take [.comma] t)
    return (p::rest,t)

def like (log : Option String) : Reader Input := fun ts => do
  let (ps,t) ← properties log 11 (← take (binding "arrayLike" ++ [.lc]) ts)
  return (.record ps,← take [.semi] t)

def actual (logged : Bool) : Reader Input := fun t => do
  let (xs,t) ← IteratorCells.Read.declaration "arr" t
  let storage := take (binding "zerothElementStorage" ++ [.word "arr",.lb,.decimal 0,.rb,.semi]) t
  let log := if logged then some "order" else none
  let (defs,t) ← ArrayIncludes.Read.many (access log storage.isSome) (storage.getD t)
  return (.array xs storage.isSome defs,t)

def comparison (name : String) : Reader Elements := fun t => do
  expect (← take (ArrayCopy.Read.compare ++ [.word name]) t)

def borrowed (receiver : String) (record logged : Bool) : Reader Case := fun t => do
  let (shape,t) ← if record then like (if logged then some "order" else none) t else actual logged t
  let bound := take (if record then binding "result" else [.word "result",.eq]) t
  let (m,t) ← delegate (bound.getD t)
  let (call,t) ← finish m true (← take [.word receiver] t)
  let t ← take [.semi] t
  let (want,t) ← if bound.isSome then do
      let (xs,t) ← comparison "result" t
      pure (some xs,t)
    else some (none,t)
  if logged then
    let (xs,t) ← comparison "order" t
    return (⟨shape,false,call,want,some xs⟩,t)
  guard want.isSome
  return (⟨shape,false,call,want,none⟩,t)

def ordinary (ts : Tokens) : Option Program := do
  let (shape,t) ← actual false ts
  let (call,t) ← direct "arr" (← take ArrayCopy.Read.compare t)
  let (xs,[]) ← expect t | none
  return .one ⟨shape,true,call,some xs,none⟩

def individual (ts : Tokens) : Option Program := do
  let (x,[]) ← borrowed "arrayLike" true false ts | none
  return .one x

def linked (ts : Tokens) : Option Program := do
  let (a,t) ← borrowed "arrayLike" true true (← take (binding "order" ++ [.lb,.rb,.semi]) ts)
  let (b,[]) ← borrowed "arr" false true (← take [.word "order",.eq,.lb,.rb,.semi] t) | none
  guard (a.result.isSome = b.result.isSome)
  return .series a b

end Read

def parse (ts : Tokens) := Read.linked ts <|> Read.individual ts <|> Read.ordinary ts
end JsProof.Test262.ArrayCopyOrder
