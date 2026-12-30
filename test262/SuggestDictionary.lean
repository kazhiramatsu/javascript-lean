import Test262PromiseDictionarySurface
import Test262PromiseDictionaryGate
import Test262PromiseDictionaryAbrupt
import Test262PromiseDictionaryTypes
import Test262PromiseDictionaryElements
import Test262PromiseDictionaryCallbacks
import Test262PromiseDictionaryResolver
import Test262PromiseDictionaryPending
import Test262PromiseDictionaryRecords
import Test262PromiseDictionaryProperties
import Lean.Data.Json

set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
open JsProof.Test262 JsProof.Values

private def choose (kind header body : String) : Option String :=
  match kind.splitOn "/" with
  | ["promiseDictionarySurface"] => do
    guard (headerOK header)
    let .ok ts := PromiseDictionarySurface.lexAll body | none
    let xs ← PromiseDictionarySurface.parse ts
    guard (PromiseDictionarySurface.verify .direct xs)
    return kind
  | ["promiseDictionarySurfaceProperty"] => do
    guard (headerOK header)
    let .ok ts := PromiseDictionarySurface.lexAll body | none
    let xs ← PromiseDictionarySurface.parse ts
    guard (PromiseDictionarySurface.verify .property xs)
    return kind
  | ["promiseDictionarySurfaceConstruct"] => do
    guard (headerOK header)
    let .ok ts := PromiseDictionarySurface.lexAll body | none
    let xs ← PromiseDictionarySurface.parse ts
    guard (PromiseDictionarySurface.verify .construct xs)
    return kind
  | ["promiseDictionarySurfaceTry"] => do
    guard (headerOK header)
    let .ok ts := PromiseDictionarySurface.lexAll body | none
    let xs ← PromiseDictionarySurface.parse ts
    guard (PromiseDictionarySurface.verify .standard xs)
    return kind
  | ["promiseDictionaryGate"] => do
    guard (headerOK header)
    let .ok ts := PromiseDictionaryGate.lexAll body | none
    let xs ← PromiseDictionaryGate.parse ts
    guard (PromiseDictionaryGate.verify xs)
    return kind
  | ["promiseDictionaryAbrupt"] => do
    guard (headerOK header)
    let .ok ts := PromiseDictionaryAbrupt.lexAll body | none
    let xs ← PromiseDictionaryAbrupt.parse ts
    guard (PromiseDictionaryAbrupt.verify xs)
    return kind
  | ["promiseDictionaryTypes"] => do
    guard (headerOK header)
    let .ok ts := PromiseDictionaryTypes.lexAll body | none
    let xs ← PromiseDictionaryTypes.parse ts
    guard (PromiseDictionaryTypes.verify xs)
    return kind
  | ["promiseDictionaryElements"] => do
    guard (headerOK header)
    let .ok ts := PromiseDictionaryElements.lexAll body | none
    let xs ← PromiseDictionaryElements.parse ts
    guard (PromiseDictionaryElements.verify xs)
    return kind
  | ["promiseDictionaryCallbacks"] => do
    guard (headerOK header)
    let .ok ts := PromiseDictionaryCallbacks.lexAll body | none
    let xs ← PromiseDictionaryCallbacks.parse ts
    guard (PromiseDictionaryCallbacks.verify xs)
    return kind
  | ["promiseDictionaryResolver"] => do
    guard (headerOK header)
    let .ok ts := PromiseDictionaryResolver.lexAll body | none
    let xs ← PromiseDictionaryResolver.parse ts
    guard (PromiseDictionaryResolver.verify xs)
    return kind
  | ["promiseDictionaryPending"] => do
    guard (headerOK header)
    let .ok ts := PromiseDictionaryPending.lexAll body | none
    let xs ← PromiseDictionaryPending.parse ts
    guard (PromiseDictionaryPending.verify false xs)
    return kind
  | ["promiseDictionaryPendingArray"] => do
    guard (headerOK header)
    let .ok ts := PromiseDictionaryPending.lexAll body | none
    let xs ← PromiseDictionaryPending.parse ts
    guard (PromiseDictionaryPending.verify true xs)
    return kind
  | ["promiseDictionaryRecords"] => do
    guard (headerOK header)
    let .ok ts := PromiseDictionaryRecords.lexAll body | none
    let xs ← PromiseDictionaryRecords.parse ts
    guard (PromiseDictionaryRecords.verify false xs)
    return kind
  | ["promiseDictionaryRecordsArray"] => do
    guard (headerOK header)
    let .ok ts := PromiseDictionaryRecords.lexAll body | none
    let xs ← PromiseDictionaryRecords.parse ts
    guard (PromiseDictionaryRecords.verify true xs)
    return kind
  | ["promiseDictionaryProperties"] => do
    guard (headerOK header)
    let .ok ts := PromiseDictionaryProperties.lexAll body | none
    let xs ← PromiseDictionaryProperties.parse ts
    guard (PromiseDictionaryProperties.verify xs)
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
