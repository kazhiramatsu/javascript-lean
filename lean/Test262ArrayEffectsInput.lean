import Test262ArrayEffectsBody

/-!
Keep ordinary non-index properties, the two bracket assignments
after an array literal and the actual numeric properties in the heap.
Only allow a fresh result variable and reject duplicate keys.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayEffects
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
namespace Read

def extras (x : String) : Nat → Reader (List (Extra × Datum))
  | 0,_ => none
  | n+1,t => do
    if let some u := take [.word x,.lb] t then
      let (k,u) ← match take [.str (ascii "i")] u with
        | some r => some (Extra.text,r)
        | none => (take [.word "true"] u).map fun r => (Extra.boolean,r)
      let (d,u) ← value (← take [.rb,.eq] u)
      let (xs,u) ← extras x n (← take [.semi] u)
      return ((k,d)::xs,u)
    return ([],t)

def listed : Reader Input := fun t => do
  let (name,t) ← word (← take [.word "var"] t)
  guard (name = "arr" ∨ name = "srcArr")
  let (xs,t) ← elements 20 (← take [.eq,.lb] t)
  let (ks,t) ← extras name 5 (← take [.semi] t)
  return (.listed name xs ks,t)

def fields : Nat → Reader (IteratorCells.PropertiesList × Option Datum × Nat)
  | 0,_ => none
  | n+1,t => do
    if let some u := take [.word "length",.colon] t then
      let (size,u) ← small u
      return (([],none,size),← take [.rc,.semi] u)
    if let some u := take [.word "non_index_property",.colon] t then
      let (v,u) ← value u
      let ((xs,d,w),u) ← fields n (← take [.comma] u)
      guard d.isNone
      return ((xs,some v,w),u)
    let (k,t) ← small t
    guard (k < Arrays.maxLength)
    let (v,t) ← value (← take [.colon] t)
    let ((xs,d,w),t) ← fields n (← take [.comma] t)
    guard (!(xs.any fun pair => pair.1 == k))
    return (((k,v)::xs,d,w),t)

def ordinary : Reader Input := fun t => do
  let ((xs,d,w),t) ← fields 18 (← take (binding "obj" ++ [.lc]) t)
  return (.ordinary xs d w,t)

def input (t : Tokens) := listed t <|> ordinary t

def setup : Reader (Variables × Function × Input) := fun t => do
  let (vars,t) ← variables 9 t
  if let some (fn,t) := callback t then
    let (o,t) ← input t
    return ((vars,fn,o),t)
  let (o,t) ← input t
  let (fn,t) ← callback t
  return ((vars,fn,o),t)

def call (o : Input) : Reader (Method × Option Datum) := fun t => do
  let start : Parts := if o.ordinaryCall then [.word "Array",.dot,.word "prototype"]
    else [.word o.name]
  let (x,t) ← word (← take (start ++ [.dot]) t)
  let m ← method x
  let tail : Parts := if o.ordinaryCall then [.dot,.word "call",.lp,.word o.name,.comma] else [.lp]
  let t ← take (tail ++ [.word "callbackfn"]) t
  if let some t := take [.comma] t then
    let (d,t) ← value t
    guard m.folds
    return ((m,some d),← take [.rp] t)
  return ((m,none),← take [.rp] t)

def capture (o : Input) (vars : Variables) : Reader (Method × Option Datum × Capture) := fun t => do
  if let some t := take [.word "var"] t then
    let (dest,t) ← word t
    guard (["resArr","newArr","testResult"].contains dest && !(vars.any fun q => q.1 == dest))
    let ((m,d),t) ← call o (← take [.eq] t)
    return ((m,d,.bind dest),← take [.semi] t)
  if let some t := take same t then
    let ((m,d),t) ← call o t
    let (v,t) ← value (← take [.comma] t)
    return ((m,d,.same v),← endAssertion t)
  if let some t := take [.word "assert",.lp] t then
    let ((m,d),t) ← call o t
    return ((m,d,.truth),← endAssertion t)
  let ((m,d),t) ← call o t
  return ((m,d,.ignore),← take [.semi] t)

end Read
end JsProof.Test262.ArrayEffects
