import Test262RegExpLegacyReceiver
import Test262RegExpLegacyDescriptor
import Test262RegExpLegacyDirect
import Test262RegExpLegacyCompile
import Lean.Data.Json

set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
open JsProof.Test262 JsProof.Values

private def choose (kind header body : String) : Option String :=
  match kind.splitOn "/" with
  | ["regExpLegacyForeign"] => do
    guard (headerOK header)
    let .ok ts := RegExpLegacyReceiver.lexAll body | none
    let p ← RegExpLegacyReceiver.parse ts
    guard (RegExpLegacyReceiver.checkAt .foreign p)
    return kind
  | ["regExpLegacyDerived"] => do
    guard (headerOK header)
    let .ok ts := RegExpLegacyReceiver.lexAll body | none
    let p ← RegExpLegacyReceiver.parse ts
    guard (RegExpLegacyReceiver.checkAt .derived p)
    return kind
  | ["regExpLegacyDescriptor"] => do
    guard (headerOK header)
    let .ok ts := RegExpLegacyDescriptor.lexAll body | none
    let p ← RegExpLegacyDescriptor.parse ts
    guard (RegExpLegacyDescriptor.check p)
    return kind
  | ["regExpLegacyDirect"] => do
    guard (headerOK header)
    let .ok ts := RegExpLegacyDirect.lexAll body | none
    let p ← RegExpLegacyDirect.parse ts
    guard (RegExpLegacyDirect.check p)
    return kind
  | ["regExpLegacyCompileForeign"] => do
    guard (headerOK header)
    let .ok ts := RegExpLegacyCompile.lexAll body | none
    let p ← RegExpLegacyCompile.parse ts
    guard (RegExpLegacyCompile.checkAt .foreign p)
    return kind
  | ["regExpLegacyCompileDerived"] => do
    guard (headerOK header)
    let .ok ts := RegExpLegacyCompile.lexAll body | none
    let p ← RegExpLegacyCompile.parse ts
    guard (RegExpLegacyCompile.checkAt .derived p)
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
