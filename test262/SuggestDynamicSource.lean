import Test262DynamicPhased
import Lean.Data.Json

set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000

open JsProof.Test262

private def select (kind header body : String) : Option String := do
  guard (header.isEmpty && kind == "dynamicSourceDormant")
  if DynamicDormant.Phased.predicts .source body false then return kind
  if DynamicDormant.Phased.predicts .source body true then return "dynamicSourceClosure"
  none

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let .ok (.arr #[.str id, .str kind, .str header, .str body]) := Lean.Json.parse line
      | throw (IO.userError "invalid input")
    if let some profile := select kind header body then
      IO.println (Lean.Json.arr #[.str profile, .str id]).compress
