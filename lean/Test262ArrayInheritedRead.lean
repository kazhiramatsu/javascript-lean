import Test262ArrayInheritedSyntax

/-!
Read own numeric properties, a replaced ordinary constructor
prototype, or one literal element hiding an Array.prototype element.
The expected array member, callback method and result binding come
from source independently.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayInherited
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text datum Reader)
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open IteratorCells (State Memory plain literal realm)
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
open IteratorMutate (setValue assigned)
open ArrayThis (checkedField checked_get)
open ArrayCallback.Gap (Replayed)
open ArrayPrepare (installed available functionProto callId)
namespace Read

def entries (name : String) : Reader Nat := fun t => do
  let (i,t) ← small (← take (binding name ++ [.lc]) t)
  guard (i < Arrays.maxLength)
  return (i,← take [.colon,.word "kValue"] t)

def length : Reader Nat := fun t => do
  let (n,t) ← small (← take [.comma,.word "length",.colon] t)
  guard (n ≤ Arrays.maxLength)
  return (n,← take [.rc,.semi] t)

def con : Parts := binding "Con" ++ [.word "function",.lp,.rp,.lc,.rc,.semi,
  .word "Con",.dot,.word "prototype",.eq,.word "proto",.semi] ++ binding "child" ++
  [.word "new",.word "Con",.lp,.rp,.semi]

def list : Parts := [.lb,.word "kValue",.rb]

def site : Reader (Shape × Parts) := fun t => do
  if let some (i,u) := entries "obj" t then
    let (n,u) ← length u
    return ((.own i n,[]),u)
  if let some (i,u) := entries "proto" t then
    if let some (n,v) := length u then
      return ((.inherited i n false,[]),← take con v)
    let (n,v) ← small (← take ([.rc,.semi] ++ con ++ [.word "child",.dot,.word "length",.eq]) u)
    guard (n ≤ Arrays.maxLength)
    return ((.inherited i n true,[]),← take [.semi] v)
  if let some u := take (binding "arr" ++ list ++ [.semi]) t then
    return ((.listed none,[.word "arr"]),u)
  if let some u := take [.word "Array",.dot,.word "prototype",.lb,.decimal 0,.rb,.eq] t then
    let (d,t) ← value u
    return ((.listed (some d),list),← take [.semi] t)
  return ((.listed none,list),t)

def call (shape : Shape) (holder : Parts) : Reader Method := fun t => do
  if let .listed _ := shape then
    let (x,t) ← word (← take (holder ++ [.dot]) t)
    return (← method x,← take [.lp,.word "callbackfn",.rp] t)
  let name := match shape with | .own .. => "obj" | _ => "child"
  let (x,t) ← word (← take [.word "Array",.dot,.word "prototype",.dot] t)
  return (← method x,← take [.dot,.word "call",.lp,.word name,.comma,.word "callbackfn",.rp] t)

def observed (x : String) : Reader Claim := fun t => do
  if let some u := take (same ++ [.word x,.dot,.word "length",.comma]) t then
    let (n,u) ← small u
    let (i,u) ← small (← take (same ++ [.word x,.lb]) (← endAssertion u))
    guard (i < Arrays.maxLength)
    return (.filtered n i,← endAssertion (← take [.rb,.comma,.word "kValue"] u))
  let (i,u) ← small (← take (same ++ [.word x,.lb]) t)
  guard (i < Arrays.maxLength)
  let (v,u) ← bool (← take [.rb,.comma] u)
  return (.valueAt i v,← endAssertion u)

def endCall (shape : Shape) (holder : Parts) (fn : Function) (t : Tokens) :
    Option (Method × Claim) := do
  if let some u := take [.word "var"] t then
    let (x,u) ← word u
    let fresh := match fn.answer with | .save .. => false | _ => true
    guard (x == "newArr" || (x == "testResult" && fresh))
    let (m,u) ← call shape holder (← take [.eq] u)
    let (test,[]) ← observed x (← take [.semi] u) | none
    return (m,test)
  if let some u := take [.word "assert",.lp] t then
    let (m,u) ← call shape holder u
    let [] ← endAssertion u | none
    return (m,.truth)
  if let some u := take same t then
    let (m,u) ← call shape holder u
    let (b,u) ← bool (← take [.comma] u)
    let [] ← endAssertion u | none
    return (m,.direct b)
  let .save _ := fn.answer | none
  let (m,u) ← call shape holder t
  let [] ← assertTrue "testResult" (← take [.semi] u) | none
  return (m,.saved)

end Read

def parse (t : Tokens) : Option Program := do
  let (shared,t) ← Read.shared t
  let (fn,t) ← Read.callback t
  let ((shape,holder),t) ← Read.site t
  let (m,result) ← Read.endCall shape holder fn t
  guard (!m.folds)
  return ⟨shared,fn,shape,m,result⟩
end JsProof.Test262.ArrayInherited
