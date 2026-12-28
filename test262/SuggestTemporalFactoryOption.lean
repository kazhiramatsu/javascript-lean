import Test262TemporalFactoryOption
import Lean.Data.Json

set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262

private def choose (header body : String) : Option String := do
  guard (headerOK header)
  let .ok ts := TemporalFactoryOption.lexAll body | none
  let p ← TemporalFactoryOption.parse ts
  guard (TemporalFactoryOption.check p)
  return "temporalFactoryOption"

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let .ok (.arr #[.str id, .str "temporalFactoryOption", .str header, .str body]) := Lean.Json.parse line
      | throw (IO.userError "invalid input")
    if let some profile := choose header body then
      IO.println (Lean.Json.arr #[.str profile, .str id]).compress
