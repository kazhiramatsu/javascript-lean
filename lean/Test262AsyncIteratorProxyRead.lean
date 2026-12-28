import Test262AsyncIteratorProxyFormat

/-!
Read both constructor calls, their log comparisons and the intervening
splice. Trap return values are the results of Reflect operations with
the raw target. Require the reset exactly between the assertions.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AsyncIteratorProxy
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
open AsyncIteratorReject (Parts)
open AsyncIteratorReject.Assertion (allocate waitOn unit)
open Assignments (ascii)


structure Trial where
  banner : Text
  input : AsyncIteratorCopy.Input
  events : List Text
  reset : Bool
  deriving Repr, Lean.ToExpr

structure Program where
  array : Trial
  arrayLike : Trial
  deriving Repr, Lean.ToExpr

namespace Read
open AsyncIteratorCopy.Read (rhs list enter object compare)

def logPush : Parts := [.word "actualCalls",.dot,.word "push",.lp]

def trap (op arg : String) (t : Tokens) : Option Tokens := do
  let args : Parts := [.lp,.word "target",.comma,.word "key",.comma,.word arg,.rp]
  let t ← take ([.word op] ++ args ++ [.lc] ++ logPush ++
    [.word (message op),.rp,.semi]) t
  take ([.word "Reflect",.dot,.word op] ++ args ++ [.semi,.rc]) (← ret t)

def constructor : Reader Text := fun t => do
  let t ← take (rhs "actualCalls" ++ [.lb,.rb,.semi,.word "function",.word "MyArray",.lp,
    .word "...",.word "args",.rp,.lc] ++ logPush) t
  let (banner,t) ← text t
  let t ← ret (← take [.rp,.semi] t)
  let t ← take [.word "new",.word "Proxy",.lp,.word "Object",.dot,.word "create",
    .lp,.word "null",.rp,.comma,.lc] t
  let t ← trap "set" "value" t
  let t ← trap "defineProperty" "descriptor" (← take [.comma] t)
  return (banner,← take [.rc,.rp,.semi,.rc] t)

def expected (x : String) : Reader (List Text) := fun t => do
  let (events,t) ← list text 12 (← take (rhs x ++ [.lb]) t)
  return (events,← take [.semi] t)

def call := take [.word "result",.eq,.word "await",.word "Array",.dot,.word "fromAsync",
  .dot,.word "call",.lp,.word "MyArray",.comma]

def assertion (x : String) (t : Tokens) : Option Tokens := do
  let t ← compare x (← take [.rp,.semi] t)
  let t ← AsyncIteratorCopy.Read.message (← take [.word "actualCalls"] t)
  take [.rp,.semi] t
end Read

def parse (ts : Tokens) : Option Program := do
  let t ← AsyncIteratorCopy.Read.enter (← Read.format ts)
  let (a,t) ← Read.expected "expectedCalls" t
  let (banner,t) ← Read.constructor t
  let t ← Read.call (← take [.word "let"] t)
  let (ns,t) ← AsyncIteratorCopy.Read.list AsyncIteratorCopy.Read.number 9 (← take [.lb] t)
  let t ← Read.assertion "expectedCalls" t
  let t ← take [.word "actualCalls",.dot,.word "splice",.lp,.decimal 0,.rp,.semi] t
  let (b,t) ← Read.expected "expectedCallsForArrayLike" t
  let (y,t) ← AsyncIteratorCopy.Read.object (← Read.call t)
  let [] ← take [.rc,.rp,.semi] (← Read.assertion "expectedCallsForArrayLike" t) | none
  return ⟨⟨banner,.array (ns.map Cell.scalar) false,a,true⟩,⟨banner,y,b,false⟩⟩
end JsProof.Test262.AsyncIteratorProxy
