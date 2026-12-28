import Test262AsyncIteratorThenableSyntax

/-!
A constructor assertion may be awaited or detached. The other
forms compare an identity, count .then calls, or verify a finally
counter on an abrupt continuation. The generator case is kept
separate because the final host call carries one undefined argument.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AsyncIteratorThenable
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
open AsyncIteratorReject.Assertion (Constructor Placement Case allocate waitOn)
open AsyncFromSync (Payload)
open AsyncIteratorReject.Assertion (attach)

namespace Read
open AsyncIteratorCopy.Read (rhs)
open AsyncIteratorReject.Read (head finish complete enter)

def cleanup (t : Tokens) : Option Program := do
  let t ← take (empty ++ counter "finallyCounter") t
  let (.rejectUndefined,t) ← object false true t | none
  let ⟨.word "inputThenable",_,false⟩::t ← take [.word "function",.word "*",.word "createInput",
    .lp,.rp,.lc,.word "try",.lc,.word "yield"] t | none
  let t ← take [.semi,.rc,.word "finally",.lc] t
  let t ← take ([.rc,.rc] ++ input ++ [.word "createInput",.lp,.rp,.semi,
    .word "try",.lc,.word "await"]) (← counted "finallyCounter" t)
  let (.absent,t) ← call t | none
  let (n,t) ← same "finallyCounter" (← take [.rc,.word "finally",.lc] t)
  complete (← take [.rc] t)
  return ⟨⟨.cleanup,.absent,false⟩,.cleanup n⟩

def exception (src : Source) (t : Tokens) : Option Program := do
  let (x,t) ← word (← take [.word "const"] t)
  guard (x = "outputPromise" ∨ x = "output")
  let (m,t) ← call (← take [.eq] t)
  let waited := (take [.word "await"] t).isSome
  let (ctor,t) ← head waited t
  complete (← finish (← take [.word x] t))
  return ⟨⟨src,m,false⟩,.rejects ctor (if waited then .saved else .detached)⟩

def successful (src : Source) (t : Tokens) : Option Program := do
  let (m,t) ← call (← take [.word "await"] t)
  let (n,t) ← same "awaitCounter" t
  complete t
  return ⟨⟨src,m,true⟩,.count n⟩

def compare (src : Source) (t : Tokens) : Option Program := do
  let (m,t) ← call (← take (rhs "output" ++ [.word "await"]) t)
  let t ← take [.word "assert",.dot,.word "compareArray",.lp,.word "output",.comma,
      .word "expected",.rp,.semi] t
  complete t
  return ⟨⟨src,m,false⟩,.identity⟩

def ordinary (input : Tokens) : Option Program := do
  if let some t := take plainZero input then return ← exception .plainZero t
  let declared := take empty input
  let array := take expected (declared.getD input)
  guard (array.isNone || declared.isSome)
  let t := array.getD (declared.getD input)
  let counter := take (counter "awaitCounter") t
  let (body,t) ← object counter.isSome declared.isSome (counter.getD t)
  let (src,t) ← source body t
  if counter.isSome then return ← successful src t
  if array.isSome then
    if let some p := compare src t then return p
  exception src t

end Read

def parse (ts : Tokens) : Option Program := do
  let t ← AsyncIteratorReject.Read.enter ts
  Read.cleanup t <|> Read.ordinary t
end JsProof.Test262.AsyncIteratorThenable
