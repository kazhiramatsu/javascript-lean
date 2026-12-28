import Test262ArrayConcatProxySyntax

/-!
A call can start with a primitive before the final object argument.
The expected length or expected TypeError comes from the assertion.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayConcatProxy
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
open ArrayEdge.Read (throwing)
open IteratorMutate (setValue assigned)
open ArrayConcatItems (spread spreadKey symbolCtor methodKey Reads)
open Proxies (Link)

namespace Read

def call : Reader Call := fun t => do
  let (xs,t) ← array t
  let t ← take [.dot,.word "concat",.lp] t
  let leading := do
    let (x,t) ← value t
    pure (x,← take [.comma] t)
  let (arg,t) := match leading with
    | none => (none,t)
    | some (v,t) => (some v,t)
  let (ref,t) ← name t
  let via := take [.dot,.word "proxy"] t
  return (⟨xs,arg,ref,via.isSome⟩,← take [.rp] (via.getD t))

def action : Reader Action := fun t => do
  if let some t := take [.word "var"] t then
    let (x,t) ← name t
    let (a,t) ← initializer x (← take [.eq] t)
    return (.decl x a,← take [.semi] t)
  if let some t := take (raises "TypeError") t then
    let (c,t) ← call t
    return (.check c none,← endRaises t)
  if let some t := take same t then
    let (c,t) ← call t
    let (n,t) ← small (← take [.dot,.word "length",.comma] t)
    return (.check c (some n),← endAssertion t)
  let (x,s) ← name t
  if let some t := take ([.lb] ++ symbol ++ [.rb,.eq,.word "true",.semi]) s then
    return (.mark x,t)
  if let some t := take ([.dot,.word "length",.eq] ++ limit ++ [.semi]) s then
    return (.limit x,t)
  return (.revoke x,← take (revoke x) t)

def actions : Nat → Tokens → Option Program
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    let (a,t) ← action t
    return a::(← actions n t)

end Read

def parse := Read.actions 22
end JsProof.Test262.ArrayConcatProxy
