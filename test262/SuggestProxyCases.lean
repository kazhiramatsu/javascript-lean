import Test262ProxyLineage
import Test262ProxyForward
import Test262ProxyDelegate
import Test262ProxyQuery
import Test262ProxyUpdate
import Test262ProxyRemove
import Test262ProxyInspect
import Test262ProxyNames
import Test262ProxyRevoke
import Lean.Data.Json

set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
open JsProof.Test262 JsProof.Values

private def choose (kind header body : String) : Option String :=
  match kind.splitOn "/" with
  | ["proxyLineage"] => do
    guard (headerOK header)
    let .ok ts := ProxyLineage.lexAll body | none
    let p ← ProxyLineage.parse ts
    guard (ProxyLineage.check p)
    return kind
  | ["proxyForward"] => do
    guard (headerOK header)
    let .ok ts := ProxyForward.lexAll body | none
    let xs ← ProxyForward.parse ts
    guard (ProxyForward.verify xs)
    return kind
  | ["proxyDelegate"] => do
    guard (headerOK header)
    let .ok ts := ProxyDelegate.lexAll body | none
    let xs ← ProxyDelegate.parse ts
    guard (ProxyDelegate.verify false xs)
    return kind
  | ["proxyDelegateArray"] => do
    guard (headerOK header)
    let .ok ts := ProxyDelegate.lexAll body | none
    let xs ← ProxyDelegate.parse ts
    guard (ProxyDelegate.verify true xs)
    return kind
  | ["proxyQuery"] => do
    guard (headerOK header)
    let .ok ts := ProxyQuery.lexAll body | none
    let xs ← ProxyQuery.parse ts
    guard (ProxyQuery.verify false xs)
    return kind
  | ["proxyQueryArray"] => do
    guard (headerOK header)
    let .ok ts := ProxyQuery.lexAll body | none
    let xs ← ProxyQuery.parse ts
    guard (ProxyQuery.verify true xs)
    return kind
  | ["proxyUpdate"] => do
    guard (headerOK header)
    let .ok ts := ProxyUpdate.lexAll body | none
    let xs ← ProxyUpdate.parse ts
    guard (ProxyUpdate.verify false xs)
    return kind
  | ["proxyUpdateArray"] => do
    guard (headerOK header)
    let .ok ts := ProxyUpdate.lexAll body | none
    let xs ← ProxyUpdate.parse ts
    guard (ProxyUpdate.verify true xs)
    return kind
  | ["proxyRemove"] => do
    guard (headerOK header)
    let .ok ts := ProxyRemove.lexAll body | none
    let xs ← ProxyRemove.parse ts
    guard (ProxyRemove.both xs)
    return kind
  | ["proxyRemoveSloppy"] => do
    guard (headerOK header)
    let .ok ts := ProxyRemove.lexAll body | none
    let xs ← ProxyRemove.parse ts
    guard (ProxyRemove.verify false xs)
    return kind
  | ["proxyRemoveStrict"] => do
    guard (headerOK header)
    let .ok ts := ProxyRemove.lexAll body | none
    let xs ← ProxyRemove.parse ts
    guard (ProxyRemove.verify true xs)
    return kind
  | ["proxyInspect"] => do
    guard (headerOK header)
    let .ok ts := ProxyInspect.lexAll body | none
    let xs ← ProxyInspect.parse ts
    guard (ProxyInspect.verify .bare xs)
    return kind
  | ["proxyInspectHelper"] => do
    guard (headerOK header)
    let .ok ts := ProxyInspect.lexAll body | none
    let xs ← ProxyInspect.parse ts
    guard (ProxyInspect.verify .helpers xs)
    return kind
  | ["proxyInspectArray"] => do
    guard (headerOK header)
    let .ok ts := ProxyInspect.lexAll body | none
    let xs ← ProxyInspect.parse ts
    guard (ProxyInspect.verify .compare xs)
    return kind
  | ["proxyNames"] => do
    guard (headerOK header)
    let .ok ts := ProxyNames.lexAll body | none
    let xs ← ProxyNames.parse ts
    guard (ProxyNames.verify false xs)
    return kind
  | ["proxyNamesArray"] => do
    guard (headerOK header)
    let .ok ts := ProxyNames.lexAll body | none
    let xs ← ProxyNames.parse ts
    guard (ProxyNames.verify true xs)
    return kind
  | ["proxyRevoke"] => do
    guard (headerOK header)
    let .ok ts := ProxyRevoke.lexAll body | none
    let xs ← ProxyRevoke.parse ts
    guard (ProxyRevoke.verify xs)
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
