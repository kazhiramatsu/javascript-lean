import Test262SmTypedDetach
import Test262SmTypedSearch
import Test262SmTypedBuffer
import Test262SmTypedCoerce
import Test262SmTypedFill
import Test262SmTypedReplace
import Test262SmTypedSet
import Test262SmTypedPoison
import Test262SmTypedShell
import Test262SmTypedEntry
import Test262SmTypedEmpty
import Test262SmTypedAccessor
import Test262SmTypedOwn
import Test262SmTypedClone
import Test262SmTypedForeign
import Test262SmTypedWrap
import Test262SmTypedAcross
import Test262SmTypedFixed
import Test262SmTypedSeal
import Test262SmTypedCompare
import Test262SmTypedBridge
import Test262SmTypedSorted
import Test262SmTypedOffset
import Test262SmTypedPoisonBuffer
import Test262SmTypedTies
import Test262SmTypedShadow
import Test262SmTypedWalk
import Test262SmTypedEnd
import Test262SmTypedIncludes
import Test262SmTypedFind
import Test262SmTypedRelative
import Test262SmTypedReverse
import Test262SmTypedLocate
import Test262SmTypedSpecies
import Lean.Data.Json

set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 28000
open JsProof.Test262 JsProof.Values

private def choose (kind header body : String) : Option String :=
  match kind.splitOn "/" with
  | ["smTypedDetach"] => do
    guard (headerOK header)
    let .ok ts := SmTypedDetach.lex body | none
    let p ← SmTypedDetach.parse ts
    guard (SmTypedDetach.approved p)
    return kind
  | ["smTypedSearch"] => do
    guard (headerOK header)
    let .ok ts := SmTypedSearch.lex body | none
    let p ← SmTypedSearch.parse ts
    guard (SmTypedSearch.approved p)
    return kind
  | ["smTypedBuffer"] => do
    guard (headerOK header)
    let .ok ts := SmTypedBuffer.lex body | none
    let p ← SmTypedBuffer.parse ts
    guard (SmTypedBuffer.approved p)
    return kind
  | ["smTypedCoerce"] => do
    guard (headerOK header)
    let .ok ts := SmTypedCoerce.lex body | none
    let p ← SmTypedCoerce.parse ts
    guard (SmTypedCoerce.approved p)
    return kind
  | ["smTypedFill"] => do
    guard (headerOK header)
    let .ok ts := SmTypedFill.lex body | none
    let p ← SmTypedFill.parse ts
    guard (SmTypedFill.approved p)
    return kind
  | ["smTypedReplace"] => do
    guard (headerOK header)
    let .ok ts := SmTypedReplace.lex body | none
    let p ← SmTypedReplace.parse ts
    guard (SmTypedReplace.approved p)
    return kind
  | ["smTypedSet"] => do
    guard (headerOK header)
    let .ok ts := SmTypedSet.lex body | none
    let p ← SmTypedSet.parse ts
    guard (p.needsDetach == false)
    guard (SmTypedSet.approved p)
    return kind
  | ["smTypedSetDetach"] => do
    guard (headerOK header)
    let .ok ts := SmTypedSet.lex body | none
    let p ← SmTypedSet.parse ts
    guard (p.needsDetach == true)
    guard (SmTypedSet.approved p)
    return kind
  | ["smTypedPoison"] => do
    guard (headerOK header)
    let .ok ts := SmTypedPoison.lex body | none
    let p ← SmTypedPoison.parse ts
    guard (SmTypedPoison.approved p)
    return kind
  | ["smTypedShell"] => do
    guard (headerOK header)
    let .ok ts := SmTypedShell.lex body | none
    let p ← SmTypedShell.parse ts
    guard (SmTypedShell.approved p)
    return kind
  | ["smTypedEntry"] => do
    guard (headerOK header)
    let .ok ts := SmTypedEntry.lex body | none
    let p ← SmTypedEntry.parse ts
    guard (SmTypedEntry.approved p)
    return kind
  | ["smTypedEmpty"] => do
    guard (headerOK header)
    let .ok ts := SmTypedEmpty.lex body | none
    let p ← SmTypedEmpty.parse ts
    guard (SmTypedEmpty.approved p)
    return kind
  | ["smTypedAccessor"] => do
    guard (headerOK header)
    let .ok ts := SmTypedAccessor.lex body | none
    let p ← SmTypedAccessor.parse ts
    guard (p.needsRealm == false)
    guard (SmTypedAccessor.approved p)
    return kind
  | ["smTypedAccessorRealm"] => do
    guard (headerOK header)
    let .ok ts := SmTypedAccessor.lex body | none
    let p ← SmTypedAccessor.parse ts
    guard (p.needsRealm == true)
    guard (SmTypedAccessor.approved p)
    return kind
  | ["smTypedOwn"] => do
    guard (headerOK header)
    let .ok ts := SmTypedOwn.lex body | none
    let p ← SmTypedOwn.parse ts
    guard (SmTypedOwn.approved p)
    return kind
  | ["smTypedClone"] => do
    guard (headerOK header)
    let .ok ts := SmTypedClone.lex body | none
    let p ← SmTypedClone.parse ts
    guard (SmTypedClone.approved p)
    return kind
  | ["smTypedForeign"] => do
    guard (headerOK header)
    let .ok ts := SmTypedForeign.lex body | none
    let p ← SmTypedForeign.parse ts
    guard (SmTypedForeign.approved p)
    return kind
  | ["smTypedWrap"] => do
    guard (headerOK header)
    let .ok ts := SmTypedWrap.lex body | none
    let p ← SmTypedWrap.parse ts
    guard (SmTypedWrap.approved p)
    return kind
  | ["smTypedAcross"] => do
    guard (headerOK header)
    let .ok ts := SmTypedAcross.lex body | none
    let p ← SmTypedAcross.parse ts
    guard (SmTypedAcross.approved p)
    return kind
  | ["smTypedFixed"] => do
    guard (headerOK header)
    let .ok ts := SmTypedFixed.lex body | none
    let p ← SmTypedFixed.parse ts
    guard (!p.detached)
    guard (SmTypedFixed.approved p)
    return kind
  | ["smTypedFixedDetach"] => do
    guard (headerOK header)
    let .ok ts := SmTypedFixed.lex body | none
    let p ← SmTypedFixed.parse ts
    guard (p.detached)
    guard (SmTypedFixed.approved p)
    return kind
  | ["smTypedSeal"] => do
    guard (headerOK header)
    let .ok ts := SmTypedSeal.lex body | none
    let p ← SmTypedSeal.parse ts
    guard (SmTypedSeal.approved p)
    return kind
  | ["smTypedCompare"] => do
    guard (headerOK header)
    let .ok ts := SmTypedCompare.lex body | none
    let p ← SmTypedCompare.parse ts
    guard (SmTypedCompare.approved p)
    return kind
  | ["smTypedBridge"] => do
    guard (headerOK header)
    let .ok ts := SmTypedBridge.lex body | none
    let p ← SmTypedBridge.parse ts
    guard (SmTypedBridge.approved p)
    return kind
  | ["smTypedSorted"] => do
    guard (headerOK header)
    let .ok ts := SmTypedSorted.lex body | none
    let p ← SmTypedSorted.parse ts
    guard (SmTypedSorted.approved p)
    return kind
  | ["smTypedOffset"] => do
    guard (headerOK header)
    let .ok ts := SmTypedOffset.lex body | none
    let p ← SmTypedOffset.parse ts
    guard (SmTypedOffset.approved p)
    return kind
  | ["smTypedPoisonBuffer"] => do
    guard (headerOK header)
    let .ok ts := SmTypedPoisonBuffer.lex body | none
    let p ← SmTypedPoisonBuffer.parse ts
    guard (SmTypedPoisonBuffer.approved p)
    return kind
  | ["smTypedTies"] => do
    guard (headerOK header)
    let .ok ts := SmTypedTies.lex body | none
    let p ← SmTypedTies.parse ts
    guard (SmTypedTies.approved p)
    return kind
  | ["smTypedShadow"] => do
    guard (headerOK header)
    let .ok ts := SmTypedShadow.lex body | none
    let p ← SmTypedShadow.parse ts
    guard (SmTypedShadow.approved p)
    return kind
  | ["smTypedWalk"] => do
    guard (headerOK header)
    let .ok ts := SmTypedWalk.lex body | none
    let p ← SmTypedWalk.parse ts
    guard (SmTypedWalk.approved p)
    return kind
  | ["smTypedEnd"] => do
    guard (headerOK header)
    let .ok ts := SmTypedEnd.lex body | none
    let p ← SmTypedEnd.parse ts
    guard (SmTypedEnd.approved p)
    return kind
  | ["smTypedIncludes"] => do
    guard (headerOK header)
    let .ok ts := SmTypedIncludes.lex body | none
    let p ← SmTypedIncludes.parse ts
    guard (SmTypedIncludes.approved p)
    return kind
  | ["smTypedFind"] => do
    guard (headerOK header)
    let .ok ts := SmTypedFind.lex body | none
    let p ← SmTypedFind.parse ts
    guard (SmTypedFind.approved p)
    return kind
  | ["smTypedRelative"] => do
    guard (headerOK header)
    let .ok ts := SmTypedRelative.lex body | none
    let p ← SmTypedRelative.parse ts
    guard (SmTypedRelative.approved p)
    return kind
  | ["smTypedReverse"] => do
    guard (headerOK header)
    let .ok ts := SmTypedReverse.lex body | none
    let p ← SmTypedReverse.parse ts
    guard (SmTypedReverse.approved p)
    return kind
  | ["smTypedLocate"] => do
    guard (headerOK header)
    let .ok ts := SmTypedLocate.lex body | none
    let p ← SmTypedLocate.parse ts
    guard (SmTypedLocate.approved p)
    return kind
  | ["smTypedSpecies"] => do
    guard (headerOK header)
    let .ok ts := SmTypedSpecies.lex body | none
    let p ← SmTypedSpecies.parse ts
    guard (SmTypedSpecies.approved p)
    return kind
  | _ => none

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let .ok (.arr #[.str id, .str kind, .str header, .str body]) := Lean.Json.parse line
      | throw (IO.userError "invalid input")
    if let some profile := choose kind header body then
      IO.println (Lean.Json.arr #[.str profile, .str id]).compress
