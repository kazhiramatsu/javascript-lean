import Test262LengthOperand
import Test262ArrayShadow
import Lean.Data.Json

set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

private def initial (body : String) : Option String := do
  let .ok ts := ArrayShadow.lexAll body | none
  let p ← ArrayShadow.parse ts
  guard (ArrayShadow.check p)
  return "arrayShadow"

private def lengthOperandCandidate (body : String) : Option String := do
  let .ok ts := LengthOperand.lexAll body | none
  let p ← LengthOperand.parse ts
  guard (LengthOperand.check p)
  return "lengthOperand"

private def choose (header body : String) : Option String := do
  guard (headerOK header)
  if let some profile := initial body then return profile
  if let some profile := lengthOperandCandidate body then return profile
  none

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let .ok (.arr #[.str id, .str "arrayShadow", .str header, .str body]) := Lean.Json.parse line
      | throw (IO.userError "invalid input")
    if let some profile := choose header body then
      IO.println (Lean.Json.arr #[.str profile, .str id]).compress
