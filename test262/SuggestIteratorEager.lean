import Test262IteratorEager
import Lean.Data.Json

set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

private def choose (header body : String) : Option String := do
  guard (headerOK header)
  let .ok ts := IteratorEager.lexAll body | none
  let p ← IteratorEager.parse ts
  guard (IteratorEager.check p)
  return "iteratorEager"

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let .ok (.arr #[.str id, .str "iteratorEager", .str header, .str body]) := Lean.Json.parse line
      | throw (IO.userError "invalid input")
    if let some profile := choose header body then
      IO.println (Lean.Json.arr #[.str profile, .str id]).compress
