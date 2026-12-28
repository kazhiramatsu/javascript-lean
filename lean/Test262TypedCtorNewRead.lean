import Test262TypedCtorNewSyntax

/-!
Bind each donor or backing buffer to the later allocation and
check. A missing NewTarget is a call without new. All punctuation
inside the throws closure and the following method calls is required.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCtorNew
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayStates (Layout target targetId bufferId)
open TypedArrayIndex (Sample Prepared Snapshot)
open ByteConversions (Column atIndex)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts FamilyZero)
open TypedCallback.Read (binding raises simple same finish array nat)
open TypedCtorProto.Read (ending)

namespace Read

def site (object : Source) : Reader (List Action) := fun t => do
  if let some t := take (ctor "sample" ++ [.word "obj",.rp,.semi]) t then
    return ([.allocate object .extensible],← openTest "sample" t)
  let t ← take (ctor "typedArray" ++ [.word "obj",.rp,.semi]) t
  let (post,t) ← shape "typedArray" none t
  return ([.allocate object post],t)

def direct (input : Setup) : Reader (List Action) := fun t => do
  match input with
  | .object a => site a t
  | .donors x y =>
    let t ← take (ctor "sample1" ++ [.word "typedArraySample1",.rp,.semi]) t
    let t ← openTest "sample1" t
    let t ← take (ctor "sample2" ++ [.word "typedArraySample2",.rp,.semi]) t
    let t ← openTest "sample2" t
    return ([.allocate (.copy x false) .extensible,.allocate (.copy y true) .extensible],t)
  | .plain =>
    if let some (a,t) := record t then return ← site a t
    if let some t := take (binding "bpe" ++ [.word "TA",.dot,.word "BYTES_PER_ELEMENT",.semi]) t then
      let (a,t) ← buffers "buffer1" "ta1" t
      let (b,t) ← buffers "buffer2" "ta2" t
      return ([a,b],t)
    if let some (b,t) := backing "buffer" false t then
      if let some t := fail [.word "buffer"] t then return ([.reject (.buffer b)],t)
      let t ← take (ctor "sample" ++ [.word "buffer",.rp,.semi]) t
      return ([.allocate (.buffer b) .extensible],← openTest "sample" t)
    if let some t := fail [] t then return ([.reject .omitted],t)
    if let some t := take (ctor "sample" ++ [.rp,.semi]) t then
      return ([.allocate .empty .extensible],← openTest "sample" t)
    let t ← take (ctor "typedArray" ++ [.rp,.semi]) t
    let (post,t) ← shape "typedArray" none t
    return ([.allocate .empty post],t)

def maker : Parts := [.word "makeCtorArg",.lp]

def via (f : Family) : Reader (List Action) := fun t => do
  if let some t := fail [.lc,.rc] t then
    return ([.reject .record,.reject .madeEmpty],← fail (maker ++ [.lb,.rb,.rp]) t)
  if let some t := take (raises "TypeError" ++ [.word "TA",.lp] ++ maker) t then
    let (n,t) ← nat t
    let t ← finish (← take [.rp,.rp,.semi,.rc] t)
    return ([.reject (.count n),.reject .infinity],← fail [.word "Infinity"] t)
  let (x,t) ← word (← take [.word "var"] t)
  let t ← take ([.eq,.word "new",.word "TA",.lp] ++ maker) t
  let (source,t) ← if let some t := take [.lb] t then do
      let (xs,t) ← literals f 17 t
      pure (Source.list true xs,t)
    else do
      let (n,t) ← nat t
      pure (.count n,t)
  let t ← take [.rp,.rp,.semi] t
  match x with
  | "sample" => return ([.allocate source .extensible],← openTest x t)
  | "subject" =>
    let (xs,t) ← items x 0 17 t
    guard (!xs.isEmpty)
    return ([.allocate source (.items xs)],t)
  | "typedArray" =>
    if let some t := fail [.word "typedArray"] t then
      let .count n := source | none
      return ([.reject (.typed n)],t)
    let (post,t) ← shape x none t
    return ([.allocate source post],t)
  | _ => none

end Read

def parse (t : Tokens) : Option Program := do
  let (setup,t) ← Read.setup t
  let ((f,through),t) ← Read.helper t
  let (steps,t) ← if through then do
      let .plain := setup | none
      Read.via f t
    else Read.direct setup t
  Read.closed through t
  return ⟨f,through,steps⟩
end JsProof.Test262.TypedCtorNew
