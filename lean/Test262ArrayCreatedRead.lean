import Test262ArrayCreatedSyntax

/-!
Read inline or named arrays, generic calls with an object literal,
and callback arithmetic. The filter and map branches carry distinct
operations through evaluation.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayCreated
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
open Compound.ArithmeticNumber (sum product quotient remainder)
namespace Read

def formula (n : Nat) : Reader Response := fun t => do
  let (a,t) ← small (← take [.lp] (← returned t))
  let (b,t) ← small (← take [.word "*",.word "val",.plus] t)
  let t ← returned (← take [.rp,.semi,.word "else"] t)
  let (c,t) ← small (← take [.lp,.word "val",.word "/"] t)
  return (.formula n a b c,← take [.rp,.semi] t)

def response : Reader Response := fun t => do
  if let some u := take [.word "if",.lp,.word "val",.word "%"] t then
    let (n,u) ← small u
    let u ← take [.rp] u
    if let some (a,u) := returning u then
      let (b,u) ← returning (← take [.word "else"] u)
      return (.modulo n a b,u)
    return ← formula n u
  let t ← returned t
  if let some t := take [.word "new",.word "Array",.lp] t then
    let (n,t) ← small t
    guard (decide (n ≤ Arrays.maxLength))
    return (.array n,← take [.rp,.semi] t)
  let (x,t) ← value t
  return (.constant x,← take [.semi] t)

def body : Reader Response := fun t => do
  let (a,t) ← response (← take (header false) t)
  return (a,← take [.rc] t)

def fields : Nat → Reader (Nat × List Entry)
  | 0,_ => none
  | fuel+1,t => do
    if let some u := take [.word "length",.colon] t then
      let (n,u) ← small u
      guard (decide (n ≤ 16))
      return ((n,[]),← take [.rc,.semi] u)
    let (k,t) ← small t
    guard (decide (k < Arrays.maxLength))
    let (v,t) ← value (← take [.colon] t)
    let ((n,xs),t) ← fields fuel (← take [.comma] t)
    guard (!(xs.any fun x => x.1 == k))
    return ((n,(k,v)::xs),t)

def destination : Reader String := fun t => do
  let (x,t) ← word (← take [.word "var"] t)
  guard (x == "resArr" || x == "newArr")
  return (x,← take [.eq] t)

def ordinary : Reader (Input × Method × String) := fun t => do
  let ((n,xs),t) ← fields 16 (← take (binding "obj" ++ [.lc]) t)
  let (name,t) ← destination t
  let (m,t) ← word (← take [.word "Array",.dot,.word "prototype",.dot] t)
  let t ← take [.dot,.word "call",.lp,.word "obj",.comma,.word "callbackfn",.rp,.semi] t
  return ((.ordinary n xs,← method m,name),t)

def literalCall : Reader (Input × Method × String) := fun t => do
  let named := declaration "srcArr" t
  let (name,t) ← destination ((named.map Prod.snd).getD t)
  let input := match named with
    | none => IteratorCells.Read.array t
    | some (xs,_) => (take [.word "srcArr"] t).map (xs,·)
  let (xs,t) ← input
  let (m,t) ← ArrayThis.Read.call t
  return ((.items xs,m,name),← take [.rp,.semi] t)

def call (t : Tokens) := ordinary t <|> literalCall t

end Read
end JsProof.Test262.ArrayCreated
