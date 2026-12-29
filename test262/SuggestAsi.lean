import Test262AsiReport
import Test262AsiCall
import Lean.Data.Json

set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 28000
open JsProof.Test262 JsProof.Values

private def choose (kind header body : String) : Option String :=
  match kind.splitOn "/" with
  | ["asiCall"] => do
    guard (headerOK header)
    let .ok ts := Asi.lexAll body | none
    let p ← Asi.Call.parse ts
    guard (Asi.Call.check p)
    return kind
  | ["asiFlow"] => do
    guard (headerOK header)
    let .ok ts := Asi.lexAll body | none
    let p ← Asi.parse ts
    guard (Asi.check p)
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
