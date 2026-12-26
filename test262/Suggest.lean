import Test262Positive
import Lean.Data.Json

/- Fast candidate discovery only. The proof run separately rechecks the
file, stages and proposition for every candidate in the kernel. -/
open JsProof.Test262 JsProof.Values

def candidate (header body : String) : Bool := Id.run do
  if !headerOK header then return false
  let .ok ts := Source.lexAll body | return false
  let some ss := Positive.parse ts | return false
  return !ss.isEmpty && ss.all Positive.Statement.check

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let .ok (.arr #[.str id, .str header, .str body]) := Lean.Json.parse line
      | throw (IO.userError "invalid input")
    if candidate header body then IO.println (Lean.Json.str id).compress
