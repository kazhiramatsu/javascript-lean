import Test262AsyncIteratorObserveSyntax

/-!
The two comparison arrays are read independently. A numeric key and
a string index share the same property spelling when observable.
Only native promise objects are accepted as elements in the bag.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AsyncIteratorObserve
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open KeyedTable.Read (take text word datum Reader)
open Keyed.Constructor (nextKey valueKey doneKey)
open Assign (lengthKey indexKey)
open IteratorObjects (iteratorKey)
open IteratorCells (State Memory)
open IteratorCells.Id (root source iterProto arrayProto stringProto arrayIter stringIter)
open IteratorCells (plain)
open AsyncIteratorCopy (Item Cell Entries request asyncKey World Ready Route)
open AsyncFromSync (Payload)
open AsyncIteratorMap (Loop Cursor)
open IteratorCells.Id (mapFn control next)
open Assignments (ascii)

namespace Read
open AsyncIteratorCopy.Read (rhs factory number list object compare message enter awaitCall)
open AsyncIteratorReject.Read (complete)

def native : Nat × Cell → Bool
  | (_,.promise _) => true
  | _ => false

def input : Reader Subject := fun t => do
  let (gen,t) := match generator t with
    | some (g,t) => (some g,t)
    | none => (none,t)
  let t ← take (rhs "actual" ++ [.lb,.rb,.semi] ++ rhs "items") t
  if let some t := take [.lc,.rc,.semi] t then
    let (ps,t) ← properties gen 13 t
    guard (!ps.isEmpty)
    return (.ordinary gen ps,t)
  guard gen.isNone
  let t ← take [.word "TemporalHelpers",.dot,.word "propertyBagObserver",.lp,
    .word "actual",.comma] t
  let (.plain (some n) xs false,t) ← object t | none
  guard (xs.all native)
  let (label,t) ← text (← take [.comma] t)
  return (.bag label n xs,← take [.rp,.semi] t)
end Read

def parse (ts : Tokens) : Option Program := do
  let (s,t) ← Read.input (← AsyncIteratorCopy.Read.enter ts)
  let t ← take [.word "items",.rp,.semi] (← AsyncIteratorCopy.Read.awaitCall "result" t)
  let t ← AsyncIteratorCopy.Read.compare "result" t
  let (xs,t) ← AsyncIteratorCopy.Read.list datum 10 (← take [.lb] t)
  let t ← take [.rp,.semi] (← AsyncIteratorCopy.Read.message t)
  let t ← AsyncIteratorCopy.Read.compare "actual" t
  let (ops,t) ← AsyncIteratorCopy.Read.list text 18 (← take [.lb] t)
  AsyncIteratorCopy.Read.finish t
  return ⟨s,xs,ops⟩
end JsProof.Test262.AsyncIteratorObserve
