import Test262AsyncIteratorRejectLoop

/-!
Bind each assertion to its expected constructor independently of
the call. There is no callback in these inputs beyond the harness
arrow, throwing getters and a one-statement generator body. The
loop binder v is lexical and every iteration is awaited before the
next pull. No getters or mutations can alter the input array.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AsyncIteratorReject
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
open IteratorCells.Id (root source iterProto arrayProto stringProto arrayIter stringIter)
open IteratorCells (plain)
open Assertion (Constructor Placement Case)
open KeyedTable.Read (Atom)

namespace Read

def call : Parts := [.word "Array",.dot,.word "fromAsync"]
def invoke := take (call ++ [.lp])

def subject : Reader Subject := fun t => do
  let t ← invoke t
  if let some t := take [.word "null",.rp] t then return (.nullish false,t)
  if let some t := take [.word "undefined",.rp] t then return (.nullish true,t)
  if let some t := take [.lb,.rb,.comma] t then
    let (v,t) ← leaf t
    return (.invalidMapper v,← take [.rp] t)
  if let some t := take [.lc,.word "get"] t then
    let (k,t) ← property t
    let t ← thrown (← take [.lp,.rp] t)
    return (.getter k,← take [.rc,.rp] t)
  let ⟨.bigint n,_,_⟩::t ← take [.lc,.word "length",.colon] t | none
  return (.bigint n,← take [.comma,.decimal 0,.colon,.decimal 0,.rc,.rp] t)

def series : Nat → Reader (List (Case Subject))
  | 0,_ => none
  | n+1,t => do
    if let some _ := complete t then return ([],t)
    let (expected,t) ← head true t
    let (action,t) ← subject t
    let (rest,t) ← series n (← finish t)
    return (⟨action,expected,.inline⟩::rest,t)

def loop (t : Tokens) : Option Program := do
  let t ← take [.word "for",.lp,.word "const",.word "v",.word "of",.lb] t
  let (xs,t) ← AsyncIteratorCopy.Read.list leaf 10 t
  let (expected,t) ← head true (← take [.rp,.lc] t)
  let (site,t) ← property (← take [.lc] (← invoke t))
  let isAsync ← match site with
    | .asyncIterator => some true
    | .iterator => some false
    | .length => none
  let t ← take [.colon,.word "v",.rc,.rp,.comma,.word (template isAsync),.rp,.semi,.rc] t
  complete t
  guard (Loop.ordered xs)
  return ⟨xs.map fun x => ⟨.badMethod site x,expected,.inline⟩⟩

def large (t : Tokens) : Option Program := do
  let (expected,t) ← head true (← take [.word "const",.word "notConstructor",.eq,.lc,.rc,.semi] t)
  let ⟨.decimal n,_,_⟩::t ← take (call ++ [.dot,.word "call",.lp,.word "notConstructor",
    .comma,.lc,.word "length",.colon]) t | none
  guard (n ≤ ArraySearch.limit)
  complete (← finish (← take [.rc,.rp] t))
  return ⟨[⟨.large n,expected,.inline⟩]⟩

def saved (s : Subject) (t : Tokens) : Option Program := do
  let t ← take ([.word "const",.word "outputPromise",.eq] ++ call ++
    [.lp,.word "input",.rp,.semi]) t
  let awaited := (take [.word "await"] t).isSome
  let (expected,t) ← head awaited t
  complete (← finish (← take [.word "outputPromise"] t))
  return ⟨[⟨s,expected,if awaited then .saved else .detached⟩]⟩

def element (t : Tokens) : Option Program := do
  let t ← take [.word "const",.word "input",.eq,.lc,.word "length",.colon,.decimal 1,
    .comma,.word "get",.decimal 0,.lp,.rp] t
  saved .element (← take [.comma,.rc,.semi] (← thrown t))

def generator (t : Tokens) : Option Program := do
  let (isAsync,t) ← match take [.word "async"] t with
    | some (⟨.word "function",_,false⟩::t) => some (true,t)
    | some _ => none
    | none => do pure (false,← take [.word "function"] t)
  let t ← thrown (← take [.word "*",.word "generateInput",.lp,.rp] t)
  saved (.generator isAsync) (← take [.word "const",.word "input",.eq,.word "generateInput",
    .lp,.rp,.semi] t)

end Read

def parse (ts : Tokens) : Option Program := do
  let t ← Read.enter ts
  if let some p := Read.loop t then return p
  if let some p := Read.large t then return p
  if let some p := Read.generator t then return p
  if let some p := Read.element t then return p
  let (cases,t) ← Read.series 10 t
  guard (!cases.isEmpty)
  Read.complete t
  return ⟨cases⟩
end JsProof.Test262.AsyncIteratorReject
