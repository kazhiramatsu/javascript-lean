import Test262HTMLDDAFrom
import Lean.Data.Json

set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

private def choose (header body : String) : Option String := do
  guard (headerOK header)
  let .ok ts := HTMLDDAFrom.lexAll body | none
  let p ← HTMLDDAFrom.parse ts
  guard (HTMLDDAFrom.check p)
  return match p.branch with
    | .array => "htmlDDAFrom"
    | .typed => "htmlDDATypedFrom"

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let .ok (.arr #[.str id, .str kind, .str header, .str body]) := Lean.Json.parse line
      | throw (IO.userError "invalid input")
    if !["htmlDDAFrom", "htmlDDATypedFrom"].contains kind then
      throw (IO.userError "unsupported profile")
    if let some profile := choose header body then
      if profile != kind then continue
      IO.println (Lean.Json.arr #[.str profile, .str id]).compress
