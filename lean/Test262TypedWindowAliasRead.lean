import Test262TypedWindowAliasSyntax

/-!
Parse numeric and BigInt columns directly. An initializer or an assertion
containing a string is outside this fragment even if its numeric conversion
would happen to give the asserted result.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedWindowAlias
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open ByteConversions (Column atIndex)
open DataViews (Bytes)
open TypedArrayIndex (Snapshot Filled region)
open TypedSetCopy (Contents)
open TypedArrays.Window (Method Request Span Bound)
open TypedSpecies (Input original resultId sourceBuffer outputBuffer selection)
open TypedWindow (output op rebase post)
open TypedArraySetup (factories tracks)
open TypedCallback (Parts)
open TypedCallback.Read (family binding same finish)
open KeyedTable.Read (take Reader)
open Assignments (ascii)

namespace Read

def cell (f : Family) : Reader Datum
  | ⟨.decimal n,_,_⟩::t =>
      if f = .numeric ∧ n ≤ 127 then some (.number (.ofNat n),t) else none
  | ⟨.bigint (.ofNat n),_,_⟩::t =>
      if f = .big ∧ n ≤ 127 then some (.big (.ofNat n),t) else none
  | _ => none

def list (f : Family) : Nat → Reader Column
  | 0,_ => none
  | n+1,t => do
    if let some t := take [.rb] t then return ([],t)
    let (x,t) ← cell f t
    if let some t := take [.rb] t then return ([x],t)
    let (xs,t) ← list f n (← take [.comma] t)
    return (x::xs,t)

def input : Reader Input := fun t => do
  let (f,t) ← family t
  let t ← take (binding "sample" ++ [.word "new",.word "TA",.lp,.word "makeCtorArg",.lp,.lb]) t
  let (xs,t) ← list f 11 t
  return (⟨f,xs⟩,← take [.rp,.rp,.semi] t)

def verify (args : Parts) (t : Tokens) : Option Tokens := do finish (← take (same ++ args) t)

def assertArray (f : Family) (x : String) : Reader Column := fun t => do
  let t ← take [.word "assert",.lp,.word "compareArray",.lp,.word x,.comma,.lb] t
  let (xs,t) ← list f 11 t
  return (xs,← finish (← take [.rp] t))

def prop : Parts := [.word "sample",.dot,.word "foo",.eq,.decimal 42,.semi]
def sub (n : Nat) : Parts := [.word "sample",.dot,.word "subarray",.lp,.decimal n,.rp,.semi]
def property : Reader Probe := fun t => do
  let (m,t) ←
    if let some t := take (prop ++ binding "result" ++
        [.word "sample",.dot,.word "slice",.lp,.rp,.semi]) t then pure (Method.slice,t)
    else do
      let t ← take ([.word "var",.word "result",.semi] ++ prop ++ [.word "result",.eq] ++ sub 0) t
      pure (Method.subarray,t)
  let t ← take (same ++ [.word "result",.dot,.word "hasOwnProperty",.lp,.str (ascii "foo"),
    .rp,.comma]) t
  if let some t := take [.word "true"] t then return (.property m true,← finish t)
  return (.property m false,← finish (← take [.word "false"] t))

def proto (x : String) : Parts :=
  [.word "Object",.dot,.word "getPrototypeOf",.lp,.word x,.rp]

def metadata (f : Family) : Reader Probe := fun t => do
  let t ← take (binding "result" ++ sub 1) t
  let t ← verify (proto "result" ++ [.comma] ++ proto "sample") t
  let t ← verify [.word "result",.dot,.word "constructor",.comma,
    .word "sample",.dot,.word "constructor"] t
  let t ← finish (← take [.word "assert",.lp,.word "result",.word "instanceof",.word "TA"] t)
  let (xs,t) ← assertArray f "sample" t
  return (.metadata xs,t)

def name (x : String) : Parts := [.word x,.dot,.word "buffer"]
def edit (f : Family) (x : String) : Reader Datum := fun t => do
  let (v,t) ← cell f (← take [.word x,.lb,.decimal 1,.rb,.eq] t)
  return (v,← take [.semi] t)

def changes (f : Family) : Reader Probe := fun t => do
  let t ← take (binding "buffer" ++ name "sample" ++ [.semi] ++ binding "result" ++ sub 1) t
  let t ← finish (← take [.word "assert",.dot,.word "notSameValue",.lp,
    .word "result",.comma,.word "sample"] t)
  let t ← verify (name "result" ++ [.comma] ++ name "sample") t
  let t ← verify (name "sample" ++ [.comma,.word "buffer"]) t
  let (x,t) ← edit f "sample" t
  let (ys,t) ← assertArray f "result" t
  let (y,t) ← edit f "result" t
  let (zs,t) ← assertArray f "sample" t
  return (.shared x ys y zs,t)

def endTest (q : Probe) : Parts :=
  if q.mutableOnly then [.rc,.comma,.word "null",.comma,.word "null",.comma,
    .lb,.str (ascii "immutable"),.rb,.rp,.semi]
  else [.rc,.rp,.semi]

end Read

def parse (area : Area) (t : Tokens) : Option Program := do
  let (a,t) ← Read.input t
  let (q,t) ← match area with
    | .own => Read.property t
    | .values => Read.metadata a.family t <|> Read.changes a.family t
  let [] ← take (Read.endTest q) t | none
  return ⟨a,q⟩
end JsProof.Test262.TypedWindowAlias
