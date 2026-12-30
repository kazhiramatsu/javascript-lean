import Test262RegExpBufferForms
import Test262RegExpBufferStart
import Test262RegExpBufferTable
import Lean.Data.Json

set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 48000
open JsProof.Test262 JsProof.Values

private def choose (kind header body : String) : Option String :=
  match kind.splitOn "/" with
  | ["regExpBufferForms"] => do
    guard (headerOK header)
    let .ok ts := RegExpBufferForms.lexAll body | none
    let p ← RegExpBufferForms.parse ts
    guard (RegExpBufferForms.check p)
    return kind
  | ["regExpBufferStart"] => do
    guard (headerOK header)
    let .ok ts := RegExpBufferStart.lexAll body | none
    let p ← RegExpBufferStart.parse ts
    guard (RegExpBufferStart.check p)
    return kind
  | ["regExpBufferEnd"] => do
    guard (headerOK header)
    let .ok ts := RegExpBufferTable.lexAll body | none
    let p ← RegExpBufferTable.parse ts
    guard (RegExpBufferTable.check .stop p)
    return kind
  | ["regExpBufferFinal"] => do
    guard (headerOK header)
    let .ok ts := RegExpBufferTable.lexAll body | none
    let p ← RegExpBufferTable.parse ts
    guard (RegExpBufferTable.check .terminal p)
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
