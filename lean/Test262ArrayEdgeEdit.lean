import Test262ArrayEdgeSyntax

/-!
Read fill, copyWithin and an expected push failure. The fill value
is a single object shared by all writes and assertion operands.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayEdge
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
open ArrayPrepare (installed available functionProto callId)
open ArrayPrepare.Read (returning)
open IteratorCells.Read (declaration)
open ArrayOrder.Read (post)
open ArrayCallback (Event Executes)
open ArraySearch (limit)
open Compound.ArithmeticNumber (sum)

namespace Read

def start : Reader Nat := fun t => do
  let (n,t) ← near (← take (binding "startIndex") t)
  return (n,← take [.semi] t)

def identity (base : Nat) : Reader Expect := fun t => do
  let (k,t) ← read (position base) t
  return (.identity k,← endAssertion (← take [.word "value"] t))

def fill (t : Tokens) : Option Edit := do
  let (begin,t) ← start (← take (binding "value" ++ [.lc,.rc,.semi]) t)
  let (n,t) ← length (← head t)
  let (a,t) ← position begin (← take (call "fill" ++ [.word "value",.comma]) t)
  let (b,t) ← position begin (← take [.comma] t)
  let goals ← three (identity begin) (← take [.rp,.semi] t)
  return ⟨n,[],[],none,some .fill,[.object expected,num a,num b],goals⟩

def present : Reader Expect := fun t => do
  let (i,t) ← small (← take same t)
  let (b,t) ← bool (← take [.word "in",.word "arrayLike",.comma] t)
  return (.present i b,← endAssertion t)

def item (i : Nat) : Reader Entry := fun t => do
  let (d,t) ← value (← take [.decimal i,.colon] t)
  return ((i,d),← take [.comma] t)

def copy (t : Tokens) : Option Edit := do
  let (begin,t) ← start t
  let (x,t) ← item 0 (← head t)
  let (y,t) ← item 1 t
  let (z,t) ← item 2 t
  let (n,t) ← length t
  let (first,t) ← store (position begin) t
  let (last,t) ← store (position begin) t
  let (k,t) ← small (← take (call "copyWithin") t)
  let (a,t) ← position begin (← take [.comma] t)
  let (b,t) ← position begin (← take [.comma] t)
  let (left,t) ← claim small (← take [.rp,.semi] t)
  let (middle,t) ← present t
  let (right,[]) ← claim small t | none
  return ⟨n,[x,y,z],[first,last],none,some .copyWithin,[num k,num a,num b],
    [left,middle,right]⟩

def block : Reader Block := fun t => do
  let (k,t) ← near (← take [.word "Object",.dot,.word "defineProperty",.lp,
    .word "arrayLike",.comma] t)
  let (v,t) ← value (← take [.comma,.lc,.word "value",.colon] t)
  let (w,t) ← bool (← take [.comma,.word "writable",.colon] t)
  let (e,t) ← bool (← take [.comma,.word "enumerable",.colon] t)
  let (c,t) ← bool (← take [.comma,.word "configurable",.colon] t)
  return (⟨k,v,w,e,c⟩,← take [.comma,.rc,.rp,.semi] t)

def push (t : Tokens) : Option Edit := do
  let (n,t) ← length (← head t)
  let (part,t) ← block t
  let (a,t) ← value (← take ([.word "assert",.dot,.word "throws",.lp,.word "TypeError",
    .comma,.word "function",.lp,.rp,.lc] ++ call "push") t)
  let (b,t) ← value (← take [.comma] t)
  let (c,t) ← value (← take [.comma] t)
  let goals ← three (claim near) (← endAssertion (← take [.rp,.semi,.rc] t))
  return ⟨n,[],[],some part,none,[.primitive a,.primitive b,.primitive c],goals⟩

end Read
end JsProof.Test262.ArrayEdge
