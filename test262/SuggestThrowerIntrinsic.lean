import Test262ThrowerIntrinsic
import Lean.Data.Json

set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

private def choose (kind header body : String) : Option String := do
  guard (headerOK header)
  guard (kind == "throwerIntrinsic" || kind == "throwerIntrinsicHelper")
  let .ok ts := ThrowerIntrinsic.lexAll body | none
  let p ← ThrowerIntrinsic.parse ts
  guard (ThrowerIntrinsic.check .both (kind == "throwerIntrinsicHelper") p)
  return kind

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let .ok (.arr #[.str id, .str kind, .str header, .str body]) := Lean.Json.parse line
      | throw (IO.userError "invalid input")
    if let some profile := choose kind header body then
      IO.println (Lean.Json.arr #[.str profile, .str id]).compress
