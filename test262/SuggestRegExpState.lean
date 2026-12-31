import Test262RegExpLocked
import Test262RegExpForeignStatic
import Test262RegExpExecColumns
import Test262RegExpShadowDescriptor
import Test262RegExpBufferQuantifier
import Test262RegExpEvalInvalid
import Test262RegExpEvalMath
import Test262StringReplaceStatics
import Test262RegExpForcedIndex
import Test262RegExpPastEnd
import Test262RegExpGuarded
import Test262RegExpPrototypeForeign
import Test262RegExpPrototypeSurface
import Test262RegExpInstanceStorage
import Test262RegExpNegativeIndex
import Lean.Data.Json

set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
open JsProof.Test262 JsProof.Values

private def choose (kind header body : String) : Option String :=
  match kind.splitOn "/" with
  | ["regExpLocked"] => do
    guard (headerOK header)
    let .ok ts := RegExpLocked.lexAll body | none
    let p ← RegExpLocked.parse ts
    guard (RegExpLocked.check p)
    return kind
  | ["regExpForeignStatic"] => do
    guard (headerOK header)
    let .ok ts := RegExpForeignStatic.lexAll body | none
    let p ← RegExpForeignStatic.parse ts
    guard (RegExpForeignStatic.check p)
    return kind
  | ["regExpExecColumns"] => do
    guard (headerOK header)
    let .ok ts := RegExpExecColumns.lexAll body | none
    let p ← RegExpExecColumns.parse ts
    guard (RegExpExecColumns.check p)
    return kind
  | ["regExpShadowDescriptor"] => do
    guard (headerOK header)
    let .ok ts := RegExpShadowDescriptor.lexAll body | none
    let p ← RegExpShadowDescriptor.parse ts
    guard (RegExpShadowDescriptor.check p)
    return kind
  | ["regExpBufferQuantifier"] => do
    guard (headerOK header)
    let .ok ts := RegExpBufferQuantifier.lexAll body | none
    let p ← RegExpBufferQuantifier.parse ts
    guard (RegExpBufferQuantifier.check p)
    return kind
  | ["regExpEvalInvalid"] => do
    guard (headerOK header)
    let .ok ts := RegExpEvalInvalid.lexAll body | none
    let p ← RegExpEvalInvalid.parse ts
    guard (RegExpEvalInvalid.check p)
    return kind
  | ["regExpEvalMath"] => do
    guard (headerOK header)
    let .ok ts := RegExpEvalMath.lexAll body | none
    let p ← RegExpEvalMath.parse ts
    guard (RegExpEvalMath.check p)
    return kind
  | ["stringReplaceStatics"] => do
    guard (headerOK header)
    let .ok ts := StringReplaceStatics.lexAll body | none
    let p ← StringReplaceStatics.parse ts
    guard (StringReplaceStatics.check p)
    return kind
  | ["regExpForcedIndex"] => do
    guard (headerOK header)
    let .ok ts := RegExpForcedIndex.lexAll body | none
    let p ← RegExpForcedIndex.parse ts
    guard (RegExpForcedIndex.check p)
    return kind
  | ["regExpPastEnd"] => do
    guard (headerOK header)
    let .ok ts := RegExpPastEnd.lexAll body | none
    let p ← RegExpPastEnd.parse ts
    guard (RegExpPastEnd.check p)
    return kind
  | ["regExpGuarded"] => do
    guard (headerOK header)
    let .ok ts := RegExpGuarded.lexAll body | none
    let p ← RegExpGuarded.parse ts
    guard (RegExpGuarded.check p)
    return kind
  | ["regExpPrototypeForeign"] => do
    guard (headerOK header)
    let .ok ts := RegExpPrototypeForeign.lexAll body | none
    let p ← RegExpPrototypeForeign.parse ts
    guard (RegExpPrototypeForeign.check p)
    return kind
  | ["regExpPrototypeSurface"] => do
    guard (headerOK header)
    let .ok ts := RegExpPrototypeSurface.lexAll body | none
    let p ← RegExpPrototypeSurface.parse ts
    guard (RegExpPrototypeSurface.check p)
    return kind
  | ["regExpInstanceStorage"] => do
    guard (headerOK header)
    let chunks ← RegExpInstanceStorage.chunks body
    guard (RegExpInstanceStorage.check (chunks.toList.map Prod.snd))
    return kind
  | ["regExpNegativeIndex"] => do
    guard (headerOK header)
    let .ok ts := RegExpNegativeIndex.lexAll body | none
    let p ← RegExpNegativeIndex.parse ts
    guard (RegExpNegativeIndex.check p)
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
