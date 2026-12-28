import Test262ArraySortHooksSyntax

/-!
Elisions survive the source reader, including adjacent comments. Own
and inherited membership tests are distinct from reading the value.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArraySortHooks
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
open IteratorCells.Id (objectCtor)
open Assignments (ascii)

namespace Read

def field (t : Tokens) : Option (Observation × Tokens) := do
  let (x,t) ← word t
  guard (x = "array" ∨ x = "logs")
  let pk : Option (Option Nat × Tokens) := do
    if let some u := take [.dot,.word "length"] t then return (none,u)
    let (k,u) ← small (← take [.lb] t)
    return (some k,← take [.rb] u)
  let (i,t) ← pk
  let (v,t) ← value (← take [.comma] t)
  return (.field (x == "logs") i v,← endAssertion t)

def membership (t : Tokens) : Option (Observation × Tokens) := do
  let own := take [.word "array",.dot,.word "hasOwnProperty",.lp] t
  let (s,t) ← text (own.getD t)
  let endOf : Parts := if own.isSome then [.rp] else [.word "in",.word "array"]
  let (b,t) ← bool (← take (endOf ++ [.comma]) t)
  return (.member own.isSome s b,← endAssertion t)

def observations : Nat → Tokens → Option (List Observation)
  | 0,_ => none
  | n+1,t => do
    let t ← take same t
    let (q,t) ← membership t <|> field t
    if t.isEmpty then return [q]
    return q::(← observations n t)

def pushLog : Parts := [.word "logs",.dot,.word "push",.lp]

end Read

def parse (t : Tokens) : Option Program := do
  let (name,t) ← text (← take [.word "const",.word "logs",.eq,.lb,.rb,.semi,
    .word "Object",.dot,.word "defineProperty",.lp,.word "Object",.dot,
    .word "prototype",.comma] t)
  let (label,t) ← text (← take ([.comma,.lc,.word "get",.lp,.rp,.lc] ++ Read.pushLog) t)
  let (v,t) ← value (← returned (← take [.rp,.semi] t))
  let (s,t) ← word (← take ([.semi,.rc,.comma,.word "set",.lp,.word "v",.rp,.lc] ++
    Read.pushLog) t)
  let '`'::pre := bytes s | none
  let (xs,t) ← IteratorCells.Read.elements 40 (← take [.rp,.semi,.rc,.rc,.rp,.semi,
    .word "const",.word "array",.eq,.lb] t)
  let checks ← Read.observations 40 (← take [.semi,.word "array",.dot,.word "sort",
    .lp,.rp,.semi] t)
  return ⟨name,label,v,pre.map Char.toNat,xs,checks⟩
end JsProof.Test262.ArraySortHooks
