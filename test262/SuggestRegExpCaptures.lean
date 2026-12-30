import Test262RegExpDirectional
import Test262RegExpDirectionalVar
import Test262RegExpMeasured
import Test262RegExpReferences
import Test262RegExpPairKeys
import Test262RegExpResultProbe
import Test262RegExpOwnGroups
import Test262RegExpGroupOrder
import Test262RegExpMatchSlots
import Test262RegExpMatchDepth
import Test262RegExpNamedSeparator
import Test262RegExpNamedIterator
import Test262RegExpNameBehind
import Lean.Data.Json

set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
open JsProof.Test262 JsProof.Values

private def choose (kind header body : String) : Option String :=
  match kind.splitOn "/" with
  | ["regExpDirectional"] => do
    guard (headerOK header)
    let .ok ts := RegExpDirectional.lexAll body | none
    let p ← RegExpDirectional.parse ts
    guard (RegExpDirectional.check p)
    return kind
  | ["regExpDirectionalVar"] => do
    guard (headerOK header)
    let .ok ts := RegExpDirectionalVar.lexAll body | none
    let p ← RegExpDirectionalVar.parse ts
    guard (RegExpDirectionalVar.check p)
    return kind
  | ["regExpMeasured"] => do
    guard (headerOK header)
    let .ok ts := RegExpMeasured.lexAll body | none
    let p ← RegExpMeasured.parse ts
    guard (RegExpMeasured.check p)
    return kind
  | ["regExpReferences"] => do
    guard (headerOK header)
    let .ok ts := RegExpReferences.lexAll body | none
    let p ← RegExpReferences.parse ts
    guard (RegExpReferences.check p)
    return kind
  | ["regExpPairKeys"] => do
    guard (headerOK header)
    let .ok ts := RegExpPairKeys.lexAll body | none
    let p ← RegExpPairKeys.parse ts
    guard (RegExpPairKeys.check p)
    return kind
  | ["regExpResultProbe"] => do
    guard (headerOK header)
    let .ok ts := RegExpResultProbe.lexAll body | none
    let p ← RegExpResultProbe.parse ts
    guard (RegExpResultProbe.check p)
    return kind
  | ["regExpOwnGroups"] => do
    guard (headerOK header)
    let .ok ts := RegExpOwnGroups.lexAll body | none
    let p ← RegExpOwnGroups.parse ts
    guard (RegExpOwnGroups.check p)
    return kind
  | ["regExpGroupOrder"] => do
    guard (headerOK header)
    let .ok ts := RegExpGroupOrder.lexAll body | none
    let p ← RegExpGroupOrder.parse ts
    guard (RegExpGroupOrder.check p)
    return kind
  | ["regExpMatchSlots"] => do
    guard (headerOK header)
    let .ok ts := RegExpMatchSlots.lexAll body | none
    let p ← RegExpMatchSlots.parse ts
    guard (RegExpMatchSlots.check p)
    return kind
  | ["regExpMatchDepth"] => do
    guard (headerOK header)
    let .ok ts := RegExpMatchDepth.lexAll body | none
    let p ← RegExpMatchDepth.parse ts
    guard (RegExpMatchDepth.check p)
    return kind
  | ["regExpNamedSeparator"] => do
    guard (headerOK header)
    let .ok ts := RegExpNamedSeparator.lexAll body | none
    let p ← RegExpNamedSeparator.parse ts
    guard (RegExpNamedSeparator.check p)
    return kind
  | ["regExpNamedIterator"] => do
    guard (headerOK header)
    let .ok ts := RegExpNamedIterator.lexAll body | none
    let p ← RegExpNamedIterator.parse ts
    guard (RegExpNamedIterator.check p)
    return kind
  | ["regExpNameBehind"] => do
    guard (headerOK header)
    let .ok ts := RegExpNameBehind.lexAll body | none
    let p ← RegExpNameBehind.parse ts
    guard (RegExpNameBehind.check p)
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
