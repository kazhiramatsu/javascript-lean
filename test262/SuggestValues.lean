import Test262SelectValues
import Lean.Data.Json

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let .ok (.arr #[.str id, .str kind, .str header, .str body]) := Lean.Json.parse line
      | throw (IO.userError "invalid input")
    if let some profile := JsProof.Discovery.values kind header body then
      IO.println (Lean.Json.arr #[.str profile, .str id]).compress
