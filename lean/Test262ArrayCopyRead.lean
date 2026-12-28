import Test262ArrayCopySyntax

/-!
The species assignment must terminate before the assertion. A
restricted production cannot hide a line break after throw or before
the arrow. Local references use the declared receiver for each case.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayCopy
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
open IteratorMutate (setValue assigned)
open Assignments (ascii)

namespace Read

def nils (ts : Tokens) : Option Program := do
  let (xs,[]) ← ArrayAt.Read.series nilReceiver ts | none
  return .nullish xs

def noThrowLine : Tokens → Option Tokens
  | ⟨.word "throw",_,_⟩::a::ts => if a.line then none else some (a::ts)
  | _ => none

def abrupt (ts : Tokens) : Option Program := do
  let t ← take [.word "function",.word "MyError",.lp,.rp,.lc,.rc,.word "var",.word "index",
    .eq,.lc,.word "valueOf",.lp,.rp,.lc] ts
  let (xs,t) ← array (← take ([.word "new",.word "MyError",.lp,.rp,.semi,.rc,.rc,.semi] ++
    raises "MyError") (← noThrowLine t))
  let (v,t) ← value (← take [.dot,.word "with",.lp,.word "index",.comma] t)
  let [] ← endRaises (← take [.rp] t) | none
  return .abrupt xs v

def species (ts : Tokens) : Option Program := do
  let (a,t) ← IteratorCells.Read.declaration "a" ts
  let t ← take [.word "a",.dot,.word "constructor",.eq,.lc,.rc,.semi,
    .word "a",.dot,.word "constructor",.lb,.word "Symbol",.dot,.word "species",.rb,.eq,
    .word "function",.lp,.rp,.lc,.rc] t
  let (x,t) ← direct "a" (← take (same ++ [.word "Object",.dot,.word "getPrototypeOf",.lp])
    (← endLine t))
  let (b,t) ← IteratorCells.Read.declaration "b" (← endAssertion (← take [.rp,.comma,
    .word "Array",.dot,.word "prototype"] t))
  let t ← noThrowLine (← take [.word "Object",.dot,.word "defineProperty",.lp,.word "b",
    .comma,.str (ascii "constructor"),.comma,.lc,.word "get",.lp,.rp,.lc] t)
  let t ← take [.word "new",.word "Test262Error",.lp] t
  let t := ((text t).map Prod.snd).getD t
  let (y,t) ← direct "b" (← take [.rp,.semi,.rc,.rc,.rp,.semi] t)
  let [] ← take [.semi] t | none
  return .species a x b y

def width : Reader Width := fun t => do
  if let some t := take [.lc,.word "valueOf",.colon,.lp,.rp] t then
    let ⟨.word "=>",_,false⟩::t := t | none
    let (d,t) ← value t
    return (.hook d,← take [.rc] t)
  let (d,t) ← value t
  return (.constant d,t)

def slots : Nat → Reader (List (Nat × Datum))
  | 0,_ => none
  | n+1,t => do
    if let some t := take [.rc] t then return ([],t)
    let (i,t) ← small t
    let (d,t) ← value (← take [.colon] t)
    if let some t := take [.rc] t then return ([(i,d)],t)
    let (xs,t) ← slots n (← take [.comma] t)
    return ((i,d)::xs,t)

def record : Reader (Width × List (Nat × Datum)) := fun t => do
  let (w,t) ← width (← take [.lc,.word "length",.colon] t)
  let (xs,t) ← slots 10 (← take [.comma] t)
  return ((w,xs),t)

def sized : Reader Sized := fun t => do
  if let some u := take (binding "arrayLike") t then
    let ((w,xs),t) ← record u
    let (m,t) ← delegate (← take (.semi :: compare) t)
    let (call,t) ← finish m true (← take [.word "arrayLike"] t)
    let (want,t) ← expect t
    return (⟨w,xs,call,want⟩,t)
  let (m,t) ← delegate (← take compare t)
  let ((w,xs),t) ← record t
  let (call,t) ← finish m true t
  let (want,t) ← expect t
  return (⟨w,xs,call,want⟩,t)

def sizedCalls (t : Tokens) : Option Program := do
  let (xs,[]) ← ArrayAt.Read.series sized t | none
  return .width xs

end Read

def parse (ts : Tokens) :=
  Read.nils ts <|> Read.abrupt ts <|> Read.species ts <|> Read.sizedCalls ts
end JsProof.Test262.ArrayCopy
