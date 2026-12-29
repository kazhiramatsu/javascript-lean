import Test262GlobalConstructor
import Lean.Data.Json

set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

private def choose (kind header body : String) : Option String := do
  guard (headerOK header)
  guard (kind == "globalConstructor" || kind == "globalDynamicConstructor")
  let .ok ts := GlobalConstructor.lexAll body | none
  let p ← GlobalConstructor.parse ts
  guard (GlobalConstructor.check .both (kind == "globalDynamicConstructor") p)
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
