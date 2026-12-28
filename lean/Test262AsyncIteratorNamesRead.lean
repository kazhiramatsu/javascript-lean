import Test262AsyncIteratorNamesLex

/-!
The mapping function returns a proxy with a single then method.
All log labels and both expected arrays come from their own
expressions. Newlines immediately following return are refused.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AsyncIteratorNames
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
open AsyncIteratorCopy (Item Cell Entries request asyncKey)
open AsyncIteratorObserve (checkArray ArrayContents confirmed orFail fieldLabel logId freshLog)
open AsyncIteratorMap (scalar multiply)
open AsyncIteratorReject.Assertion (allocate waitOn attach unit)
open Assignments (ascii)

structure Program where
  mapping : Text
  factor : Nat
  values : List Nat
  result : List Datum
  calls : List Text
  deriving Repr, Lean.ToExpr

namespace Read
open AsyncIteratorCopy.Read (rhs list number message compare awaitCall)
open AsyncIteratorReject.Read (enter)
open AsyncIteratorMap.Read (adjacent)
open AsyncIteratorReject (Parts)

def push : Parts := [.word "calls",.dot,.word "push",.lp]

def mapper : Reader (Text × Nat) := fun t => do
  let t ← take ([.word "function",.word "mapping",.lp,.word "val",.comma,.word "ix",.rp,.lc]
    ++ push) t
  let (msg,t) ← text t
  let t ← adjacent (← take ([.rp,.semi] ++ rhs "thenableName" ++
    [.word nameToken,.semi,.word "return"]) t)
  let t ← take ([.word "TemporalHelpers",.dot,.word "propertyBagObserver",.lp,
    .word "calls",.comma,.lc,.word "then",.lp,.word "resolve",.comma,.word "reject",.rp,.lc]
    ++ push ++ [.word callToken,.rp,.semi,.word "resolve",.lp,.word "val",.word "*"]) t
  let (n,t) ← number t
  let t ← take [.rp,.semi,.rc,.rc,.comma,.word "thenableName",.rp] t
  return ((msg,n),← take [.rc] ((take [.semi] t).getD t))

def parse (t : Tokens) : Option Program := do
  let t ← take (rhs "calls" ++ [.lb,.rb,.semi] ++ rhs "expected" ++ [.lb]) t
  let (log,t) ← list text 27 t
  let ((msg,factor),t) ← mapper (← take [.semi] t)
  let t ← awaitCall "result" (← enter t)
  let (xs,t) ← list number 9 (← take [.lb] t)
  let t ← take [.comma,.word "mapping",.rp,.semi] t
  let (result,t) ← list datum 9 (← take [.lb] (← compare "result" t))
  let t ← take [.rp,.semi] (← message t)
  let t ← take [.word "expected"] (← compare "calls" t)
  AsyncIteratorCopy.Read.finish t
  return ⟨msg,factor,xs,result,log⟩
end Read

def parse := Read.parse
end JsProof.Test262.AsyncIteratorNames
