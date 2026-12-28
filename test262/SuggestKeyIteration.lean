import Test262KeyIteration
import Test262KeySequence
import Lean.Data.Json

set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

private def initial (body : String) : Option String := do
  let .ok ts := KeyIteration.lexAll body | none
  let p ← KeyIteration.parse ts
  guard (KeyIteration.check p)
  return "keyIteration"

private def choose (header body : String) : Option String := do
  guard (headerOK header)
  if let some name := initial body then return name
  let .ok ts := KeySequence.lexAll body | none
  let p ← KeySequence.parse ts
  guard (KeySequence.check p)
  return "keySequence"

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let .ok (.arr #[.str id, .str "keyIteration", .str header, .str body]) := Lean.Json.parse line
      | throw (IO.userError "invalid input")
    if let some profile := choose header body then
      IO.println (Lean.Json.arr #[.str profile, .str id]).compress
