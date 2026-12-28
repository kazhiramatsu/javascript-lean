import Test262AsyncIteratorMapSyntax

/-!
The lower and upper bounds of each producer and the comparison
array come from independent tokens, except when the same identifier
is actually used as both input and expectation. The reserved promised
value and the array of promises are never parsed as numeric literals.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AsyncIteratorMap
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
open Assignment.Closing (returnKey)
open AsyncIteratorReject (Parts)
open AsyncIteratorReject.Assertion (allocate waitOn)
open AsyncFromSync (Payload)
open AsyncIteratorReject.Assertion (attach establish)
open AsyncIteratorCopy (Item request asyncKey Cell Entries)

namespace Read
open AsyncIteratorCopy.Read (rhs factory number compare finish awaitCall)
open AsyncIteratorReject.Read (enter complete)

def delegate (t : Tokens) : Option Tokens := do
  let ⟨.word "function",_,false⟩::t ← take [.word "async"] t | none
  let t ← take [.word "*",.word "generateInput",.lp,.rp,.lc,.word "yield"] t
  take [.word "*"] (← adjacent t)

def input := rhs "input"
def generatorCall : Parts :=
  [.semi,.rc] ++ input ++ [.word "generateInput",.lp,.rp,.semi]

def counter : Parts := [.word "let",.word "awaitCounter",.eq,.decimal 0,.semi]

def counted : Reader Input := fun t => do
  if let some t := take (counter ++ input) t then return ← plain t
  let (xs,t) ← numeric (← take [.lb] (← delegate t))
  return (.delegated xs,← take (generatorCall ++ counter) t)

def mapped (t : Tokens) : Option Program := do
  let (src,t) ← counted t
  let t ← take ([.word "await"] ++ factory ++ [.word "input",.comma]) t
  let (a,t) ← match take [.word "async"] t with
    | some t => do pure (true,← adjacent t)
    | none => some (false,t)
  let ⟨.word "++",_,false⟩::t ← take [.word "v",.arrow,.lc,.word "return",.lc,.word "then",
    .lp,.word "resolve",.comma,.word "reject",.rp,.lc,.word "awaitCounter"] t | none
  let t ← take [.semi,.word "resolve",.lp,.word "v",.rp,.semi,.rc,.comma,.rc,.semi,.rc,
    .rp,.semi,.word "assert",.dot,.word "sameValue",.lp,.word "awaitCounter",.comma] t
  let (n,t) ← number t
  complete (← take [.rp,.semi] t)
  return ⟨src,.thenable a,.count n⟩

def compareExpected (t : Tokens) : Option Unit := do
  let t ← take [.word "input",.rp,.semi] (← awaitCall "output" t)
  finish (← take [.word "expected"] (← compare "output" t))

def values (t : Tokens) : Option Program := do
  let (xs,t) ← numeric (← take (rhs "expected" ++ [.lb]) t)
  let t ← delegate (← take [.semi] t)
  compareExpected (← take ([.word "expected"] ++ generatorCall) t)
  return ⟨.delegated xs,.absent,.compare xs⟩

def wrapped (t : Tokens) : Option Program := do
  let t ← take (rhs "prom" ++ promise ++ [.lc,.rc,.rp,.semi] ++ rhs "expected" ++
    [.lb,.word "prom",.rb,.semi]) t
  let t ← take [.word "function",.word "createInput",.lp,.rp,.lc,.word "return",.lc,
    .lb,.word "Symbol",.dot,.word "asyncIterator",.rb,.lp,.rp,.lc,.word "let",
    .word "i",.eq,.decimal 0,.semi,.word "return",.lc,.word "async"] t
  let t ← take [.word "next",.lp,.rp,.lc,.word "if",.lp,.word "i",.word ">",.decimal 0,
    .rp,.lc,.word "return",.lc,.word "done",.colon,.word "true",.rc,.semi,.rc] (← adjacent t)
  let ⟨.word "++",_,false⟩::t ← take [.word "i"] t | none
  let t ← take [.semi,.word "return",.lc,.word "value",.colon,.word "prom",.comma,
    .word "done",.colon,.word "false",.rc] t
  let t := (take [.semi] t).getD t
  let t ← take ([.rc,.comma,.rc,.semi,.rc,.comma,.rc,.semi,.rc] ++ input ++
    [.word "createInput",.lp,.rp,.semi]) t
  compareExpected t
  return ⟨.wrapped,.absent,.identity⟩

end Read

def parse (t : Tokens) : Option Program := do
  if let some ts := AsyncIteratorReject.Read.enter t then
    return ← Read.mapped ts <|> Read.values ts <|> Read.wrapped ts
  Read.standard t
end JsProof.Test262.AsyncIteratorMap
