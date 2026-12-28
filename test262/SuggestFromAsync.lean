import Test262AsyncIteratorCopy
import Test262AsyncIteratorReject
import Test262AsyncIteratorClose
import Test262AsyncIteratorWait
import Test262AsyncIteratorThenable
import Test262AsyncIteratorMap
import Test262AsyncIteratorConstruct
import Test262AsyncIteratorThis
import Test262AsyncIteratorObserve
import Test262AsyncIteratorNames
import Test262AsyncIteratorIsolation
import Test262AsyncIteratorTwin
import Test262AsyncIteratorProxy
import Lean.Data.Json

set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
open JsProof.Test262 JsProof.Values

private def choose (kind header body : String) : Option String :=
  match kind.splitOn "/" with
  | ["asyncIteratorCopy"] => do
    guard (headerOK header)
    let .ok ts := AsyncIteratorCopy.lexAll body | none
    let p ← AsyncIteratorCopy.parse ts
    guard (AsyncIteratorCopy.verify false p)
    return kind
  | ["asyncIteratorCopyValues"] => do
    guard (headerOK header)
    let .ok ts := AsyncIteratorCopy.lexAll body | none
    let p ← AsyncIteratorCopy.parse ts
    guard (AsyncIteratorCopy.verify true p)
    return kind
  | ["asyncIteratorReject"] => do
    guard (headerOK header)
    let .ok ts := AsyncIteratorReject.lexAll body | none
    let p ← AsyncIteratorReject.parse ts
    guard p.both
    return kind
  | ["asyncIteratorClose"] => do
    guard (headerOK header)
    let .ok ts := AsyncIteratorClose.lexAll body | none
    let p ← AsyncIteratorClose.parse ts
    guard p.both
    return kind
  | ["asyncIteratorWait"] => do
    guard (headerOK header)
    let .ok ts := AsyncIteratorWait.lexAll body | none
    let p ← AsyncIteratorWait.parse ts
    guard p.both
    return kind
  | ["asyncIteratorThenable"] => do
    guard (headerOK header)
    let .ok ts := AsyncIteratorThenable.lexAll body | none
    let p ← AsyncIteratorThenable.parse ts
    guard (AsyncIteratorThenable.verify .standard p)
    return kind
  | ["asyncIteratorThenableValues"] => do
    guard (headerOK header)
    let .ok ts := AsyncIteratorThenable.lexAll body | none
    let p ← AsyncIteratorThenable.parse ts
    guard (AsyncIteratorThenable.verify .values p)
    return kind
  | ["asyncIteratorFinally"] => do
    guard (headerOK header)
    let .ok ts := AsyncIteratorThenable.lexAll body | none
    let p ← AsyncIteratorThenable.parse ts
    guard (AsyncIteratorThenable.verify .cleanup p)
    return kind
  | ["asyncIteratorMap"] => do
    guard (headerOK header)
    let .ok ts := AsyncIteratorMap.lexAll body | none
    let p ← AsyncIteratorMap.parse ts
    guard (AsyncIteratorMap.verify .standard p)
    return kind
  | ["asyncIteratorMapCounter"] => do
    guard (headerOK header)
    let .ok ts := AsyncIteratorMap.lexAll body | none
    let p ← AsyncIteratorMap.parse ts
    guard (AsyncIteratorMap.verify .counter p)
    return kind
  | ["asyncIteratorMapValues"] => do
    guard (headerOK header)
    let .ok ts := AsyncIteratorMap.lexAll body | none
    let p ← AsyncIteratorMap.parse ts
    guard (AsyncIteratorMap.verify .values p)
    return kind
  | ["asyncIteratorConstruct"] => do
    guard (headerOK header)
    let .ok ts := AsyncIteratorConstruct.lexAll body | none
    let p ← AsyncIteratorConstruct.parse ts
    guard (AsyncIteratorConstruct.verify false p)
    return kind
  | ["asyncIteratorConstructValues"] => do
    guard (headerOK header)
    let .ok ts := AsyncIteratorConstruct.lexAll body | none
    let p ← AsyncIteratorConstruct.parse ts
    guard (AsyncIteratorConstruct.verify true p)
    return kind
  | ["asyncIteratorThis"] => do
    guard (headerOK header)
    guard (AsyncIteratorThis.candidate false body && AsyncIteratorThis.candidate true body)
    return kind
  | ["asyncIteratorThisSloppy"] => do
    guard (headerOK header)
    guard (AsyncIteratorThis.candidate false body)
    return kind
  | ["asyncIteratorThisStrict"] => do
    guard (headerOK header)
    guard (AsyncIteratorThis.candidate true body)
    return kind
  | ["asyncIteratorObserve"] => do
    guard (headerOK header)
    let .ok ts := AsyncIteratorObserve.lexAll body | none
    let some p := AsyncIteratorObserve.parse ts | none
    guard p.both
    return kind
  | ["asyncIteratorNames"] => do
    guard (headerOK header)
    let .ok ts := AsyncIteratorNames.lexAll body | none
    let some p := AsyncIteratorNames.parse ts | none
    guard p.both
    return kind
  | ["asyncIteratorIsolation"] => do
    guard (headerOK header)
    let .ok ts := AsyncIteratorIsolation.lexAll body | none
    let some p := AsyncIteratorIsolation.parse ts | none
    guard p.both
    return kind
  | ["asyncIteratorTwin"] => do
    guard (headerOK header)
    let .ok ts := AsyncIteratorTwin.lexAll body | none
    let some p := AsyncIteratorTwin.parse ts | none
    guard p.both
    return kind
  | ["asyncIteratorProxy"] => do
    guard (headerOK header)
    let .ok ts := AsyncIteratorProxy.lexAll body | none
    let some p := AsyncIteratorProxy.parse ts | none
    guard p.both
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
