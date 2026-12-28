import Test262ArrayIncludesSyntax

/-!
Every accessor definition has only a get attribute. Assignments
to zero, which would hit a getter-only property, are not accepted.
Only a further indexed data read may follow the last length test.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayIncludes
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text number Reader)
open IteratorCells (State Memory plain literal)
open IteratorCells.Read (binding value)
open IteratorCells.Id (root source control expected repeated arrayCtor arrayProto global)
open Assign (lengthKey indexKey)
open ArrayThis.Read (returned bool eq3)
open ArrayPrepare.Read (small raises endRaises)
open ArraySearch (Method Request Query Trail Visits Searches)
open Proxies (Link)
open Iteration
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open ArrayThis (checkedField checked_get methodId variableSlot)
open ArrayPrepare (functionProto callId)
open ArrayEdge (pushId push)
open IteratorMutate (setValue assigned)

namespace Read

def index : Reader Nat := fun t => do
  let (i,t) ← small (← take [.word "obj",.lb] t)
  guard (decide (0 < i))
  return (i,← take [.rb] t)

def write : Reader (Nat × Datum) := fun t => do
  let (i,t) ← index t
  let (d,t) ← value (← take [.eq] t)
  return ((i,d),← take [.semi] t)

def accessor (k : String) : Parts :=
  [.word "Object",.dot,.word "defineProperty",.lp,.word "obj",.comma,
    .str (Assignments.ascii k),.comma,.lc,.word "get",.colon,.word "function",.lp,.rp,.lc]

def endGet : Parts := [.semi,.rc,.rc,.rp,.semi]

def effect : Reader Effect := fun t => do
  let t ← take ([.word "function",.word "getCleanObj",.lp,.rp,.lc] ++ binding "obj" ++
    [.lc,.rc,.semi] ++ accessor "length" ++ accessor "0") t
  let (a,t) ← write t
  let (b,t) ← write t
  let (x,t) ← value (← returned t)
  let (n,t) ← number (← returned (← take endGet t))
  let t ← returned (← take endGet t)
  return (⟨a,b,x,n⟩,← take [.word "obj",.semi,.rc,.word "var",.word "obj",.semi] t)

def clean : Reader Check := fun t => do
  check "obj" (← take [.word "obj",.eq,.word "getCleanObj",.lp,.rp,.semi] t)

def several {α : Type} (r : Reader α) : Nat → Reader (List α)
  | 0,_ => none
  | n+1,t => do
    if let some (a,t) := r t then
      let (xs,t) ← several r n t
      return (a::xs,t)
    return ([],t)

def many {α : Type} (r : Reader α) : Reader (List α) := fun t => do
  let (x,t) ← r t
  let (xs,t) ← several r 6 t
  return (x::xs,t)

def finalField : Reader (Nat × Datum) := fun t => do
  let (i,t) ← index (← take same t)
  let (d,t) ← value (← take [.comma] t)
  return ((i,d),← endAssertion t)

end Read

def parse (t : Tokens) : Option Program := do
  if let some t := take (binding "includes" ++ [.word "Array",.dot,.word "prototype",
      .dot,.word "includes",.semi]) t then
    let (xs,[]) ← Read.many Read.pair t | none
    return .nullish xs
  if let some (a,t) := Read.trap t then
    let (xs,[]) ← Read.many Read.logged t | none
    return .proxy a xs
  let (e,t) ← Read.effect t
  let (xs,t) ← Read.many Read.clean t
  let (p,[]) ← Read.finalField t | none
  return .accessor e xs p
end JsProof.Test262.ArrayIncludes
