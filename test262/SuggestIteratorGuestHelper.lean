import Test262IteratorGuestHelper
import Lean.Data.Json

set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

private def choose (header body : String) : Option String := do
  guard (headerOK header)
  let .ok ts := IteratorGuestHelper.lexAll body | none
  let p ← IteratorGuestHelper.parse ts
  guard (IteratorGuestHelper.check p)
  return "iteratorGuestHelper"

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let .ok (.arr #[.str id, .str "iteratorGuestHelper", .str header, .str body]) := Lean.Json.parse line
      | throw (IO.userError "invalid input")
    if let some profile := choose header body then
      IO.println (Lean.Json.arr #[.str profile, .str id]).compress
