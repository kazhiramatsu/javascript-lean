import Test262TypedChangeKindShadow

/-!
Three fresh receiver scopes. A constructor value, a species object
and a throwing accessor would be observable through ordinary Get.
Each operation uses its implicit intrinsic instead.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedChangeKind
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

open TypedChange (Row Action Origin Invoked)
open TypedSpecies (initial State Memory Edit Changed symbol customId resultId call)
open SpeciesConstructor (ctorKey)
open TypedArrayFamily (address)
open TypedArrayInstances (created PrototypeRead)
open TypedArrays.Species (Created)
open TypedSameType (intrinsic allocate)
abbrev Tokens := TypedChange.Tokens
def lexAll := TypedChange.lexAll

structure Program where
  row : Row
  deriving Repr, Lean.ToExpr

namespace Read

def creation (first : Bool) : Reader Origin := fun ts => do
  let t ← take ((if first then [.word "var"] else []) ++
    [.word "ta",.eq,.word "new",.word "TA",.lp,.word "makeCtorArg",.lp]) ts
  if let some t := take [.decimal 0,.rp,.rp,.semi] t then return (.countZero,t)
  let (xs,t) ← TypedChange.Read.array t
  return (.literal true xs,← take [.rp,.rp,.semi] t)

def other (t : Tokens) : Option Tokens := do
  let (⟨.equal true false,_,_⟩::t) ← take [.word "TA"] t | none
  take [.word "Uint8Array",.word "?",.word "Int32Array",.colon,.word "Uint8Array"] t

def assign (box : Bool) (t : Tokens) : Option Tokens := do
  let t ← take [.word "ta",.dot,.word "constructor",.eq] t
  if box then
    let t ← take [.lc,.lb,.word "Symbol",.dot,.word "species",.rb,.colon] t
    return ← take [.comma,.rc,.semi] (← other t)
  take [.semi] (← other t)

def asserted : Reader Action := fun t => do
  let t ← take (same ++ [.word "Object",.dot,.word "getPrototypeOf",.lp,.word "ta"]) t
  let (a,t) ← TypedChange.Read.op false t
  return (a,← take [.rp,.comma,.word "TA",.dot,.word "prototype",.rp,.semi] t)

def poison (ts : Tokens) : Option Tokens := do
  let (⟨.word "new",_,false⟩::t) ← take [.word "Object",.dot,.word "defineProperty",
    .lp,.word "ta",.comma,.str (ascii "constructor"),.comma,.lc,.word "get",.lp,.rp,.lc,
    .word "throw"] ts | none
  let (_,t) ← text (← take [.word "Test262Error",.lp] t)
  take [.rp,.semi,.rc,.rc,.rp,.semi,.word "ta"] t

end Read

def parse (ts : Tokens) : Option Program := do
  let (o,t) ← Read.creation true (← TypedWith.Read.arrow ts)
  let (a,t) ← Read.asserted (← Read.assign false t)
  let (o',t) ← Read.creation false t
  let (b,t) ← Read.asserted (← Read.assign true t)
  let (o'',t) ← Read.creation false t
  let (c,t) ← TypedChange.Read.op false (← Read.poison t)
  let [] ← take [.semi,.rc,.rp,.semi] t | none
  guard (o = o' ∧ o = o'' ∧ a = b ∧ b = c)
  return ⟨⟨o,a,← TypedChange.apply o.cells a⟩⟩
end JsProof.Test262.TypedChangeKind
