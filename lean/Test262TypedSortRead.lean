import Test262TypedSortBatch

/-!
Typed-array sort assertions. Preserve direct BigInt64, nullable helper
filters, float and integer rosters, signed concatenation, and indexed
NaN assertions. Consume all calls and expected values.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSort
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayIndex (Snapshot)
open ByteConversions (Column atIndex)
open DataViews (Bytes History Encoding Update Admits replay)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding same raises finish)
open TypedArrays.Replacement (Plan Checked plan)
open TypedColumn (normalize Writes Normalized)
open TypedArrayStates (Layout target targetId bufferId callbackId)
open TypedWith (Image fetches Copied)
open TypedSameType (Independent Stored)
open TypedSpeciesDefault (fresh)
open TypedArrayBrands (Entry resolve enter)
open TypedSpan (Every every)
open TypedCtorNew (Source Made)
open TypedArrays.Order (InOrder)

open TypedColumn (Built witness ready)
open TypedChange (Gathered)
open TypedArrayIndex (Sample)
open ArraySort (Keyer SortKey)
open TypedArrays.Order (order)
open TypedArrays.Species (big)
inductive Area where
  | identity | explicit | values
  deriving Repr, Lean.ToExpr, DecidableEq

structure Program where
  area : Area
  batches : List Batch
  deriving Repr, Lean.ToExpr

namespace Read

def indices : Nat → Nat → Reader Column
  | 0,_,t => some ([],t)
  | n+1,i,t => do
    let (x,t) ← datum (← take (same ++ [.word "sample",.lb,.decimal i,.rb,.comma]) t)
    let (xs,t) ← indices n (i+1) (← finish t)
    return (x::xs,t)

def asserted (xs : Column) (indexed : Bool) : Reader Row := fun t => do
  let t ← take (call ++ [.rp,.semi]) t
  if indexed then
    guard (!xs.isEmpty)
    let (ys,t) ← indices xs.length 0 t
    return (⟨xs,.once,ys⟩,t)
  let (ys,t) ← values (← take [.word "assert",.lp,.word "compareArray",.lp,.word "sample",.comma] t)
  return (⟨xs,.once,ys⟩,← finish (← take [.rp] t))

def rows (indexed : Bool) : Nat → Reader (List Row)
  | 0,_ => none
  | n+1,t => do
    if let some t := take [.rc] t then return ([],t)
    let (xs,t) ← start (← take [.word "sample",.eq] t)
    let (r,t) ← asserted xs indexed t
    let (rs,t) ← rows indexed n t
    return (r::rs,t)

def declarations (indexed : Bool) : Reader (List Row) := fun t => do
  if let some t := take [.word "var",.word "sample",.semi] t then
    return ← rows indexed 5 t
  let (xs,t) ← start (← take (binding "sample") t)
  let (r,t) ← asserted xs indexed t
  return ([r],← take [.rc] t)

def group (f : Family) : Reader Group := fun t => do
  if let some t := take [.word "null"] t then return (simple f,t)
  guard (f = .numeric)
  if let some t := take [.word "intArrayConstructors"] t then return (.ints,t)
  let t ← take [.word "floatArrayConstructors"] t
  if let some t := take [.dot,.word "concat",.lp,.lb,.word "Int8Array",.comma,.word "Int16Array",
      .comma,.word "Int32Array",.rb,.rp] t then return (.signed,t)
  return (.floats,t)

def series (indexed : Bool) : Reader Batch := fun t => do
  let (f,t) ← TypedCallback.Read.family t
  let (rs,t) ← declarations indexed t
  let (g,t) ← group f (← take [.comma] t)
  return (⟨g,rs⟩,← take mutableOnly t)

def all : Nat → Tokens → Option (List Batch)
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    if let some t := take (binding "sample" ++ [.word "new",.word "BigInt64Array",.lp]) t then
      let (xs,t) ← values t
      let (r,[]) ← asserted xs false (← take [.rp] t) | none
      return [⟨.direct,[r]⟩]
    let (b,t) ← series false t
    return b :: (← all n t)

end Read

def parse (area : Area) (ts : Tokens) : Option Program := do
  match area with
  | .identity =>
    if let some b := Read.alias ts then return ⟨area,[b]⟩
    let (b,[]) ← Read.series true ts | none
    return ⟨area,[b]⟩
  | .explicit => return ⟨area,[← Read.repeated ts]⟩
  | .values => return ⟨area,← Read.all 6 ts⟩
end JsProof.Test262.TypedSort
