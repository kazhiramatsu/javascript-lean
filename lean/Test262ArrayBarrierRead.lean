import Test262ArrayBarrierSyntax

/-!
The testResult binding may hold a returned array or a mutable marker.
Those scopes cannot be combined. Read the optional reduction seed
and every observed property of the returned array.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayBarrier
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text datum Reader)
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open IteratorCells.Read (binding)
open IteratorCells.Id (root source global mapFn control expected repeated)
open ArrayCallback (Method Invocation Trail)
open Assign (lengthKey indexKey)
open Iteration
open Assignments (ascii)

open ArrayThis (methodName methodId variableSlot)
open IteratorCells.Id (arrayProto arrayCtor)
open ArrayThis.Read (bool eq3 header returned initBool method)
open ArrayPrepare.Read (small assertTrue)
open IteratorCells.Read (value elements)
open ArrayPrepare.Read (returning)
open IteratorCells.Read (declaration)
open IteratorCells (plain literal)
open ArrayCallback (Event)
open Properties (Fields)

def Response.saves : Response → Bool
  | .mark .. => true
  | _ => false

namespace Read

inductive Capture where
  | ignored | truth | check | saved (name : String)

def capture : Reader Capture := fun t => do
  if let some t := take [.word "assert",.lp] t then return (.truth,t)
  if let some t := take same t then return (.check,t)
  if let some t := take (binding "newArr") t then return (.saved "newArr",t)
  if let some t := take (binding "testResult") t then return (.saved "testResult",t)
  return (.ignored,t)

def goal (hasMarker : Bool) (c : Capture) (t : Tokens) : Option Goal := do
  match c with
  | .ignored =>
    guard hasMarker
    let [] ← assertTrue "testResult" (← take [.semi] t) | none
    return .marker
  | .truth =>
    let [] ← endAssertion t | none
    return .truth
  | .check =>
    let (b,t) ← bool (← take [.comma] t)
    let [] ← endAssertion t | none
    return .same b
  | .saved x =>
    guard (!hasMarker)
    let (n,t) ← small (← take ([.semi] ++ same ++ [.word x,.dot,.word "length",.comma]) t)
    let (i,t) ← small (← take (same ++ [.word x,.lb]) (← endAssertion t))
    let (d,t) ← value (← take [.rb,.comma] t)
    let [] ← endAssertion t | none
    return .mapped n i d

def arg (fold : Bool) : Reader (Option Datum) := fun t => do
  if let some t := take [.rp] t then return (none,t)
  guard fold
  let (v,t) ← value (← take [.comma] t)
  return (some v,← take [.rp] t)

end Read

def parse (t : Tokens) : Option Program := do
  let (cb,t) ← Read.handler t
  let (items,t) ← declaration "arr" t
  guard (items.all Option.isSome)
  let (defs,t) ← Read.definitions items.length t
  let (c,t) ← Read.capture t
  let (m,t) ← ArrayThis.Read.call (← take [.word "arr"] t)
  guard (decide (m.folds = cb.folds))
  guard (if m.descending then decide (defs.fixed < defs.trigger) else decide (defs.trigger < defs.fixed))
  let (arg,t) ← Read.arg m.folds t
  return ⟨items,defs,cb,m,arg,← Read.goal cb.response.saves c t⟩
end JsProof.Test262.ArrayBarrier
