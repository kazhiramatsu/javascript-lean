import Test262PrototypeAttributes
import Test262PrototypeChange
import Test262PrototypeBoundary
import Lean.Data.Json

set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000

open JsProof.Test262

private def select (kind header body : String) : Option String := do
  guard (headerOK header)
  let .ok ts := SearchScripts.lexAll body | none
  if kind = "prototypeAttributes" then
    let steps ← PrototypeAttributes.parse ts
    guard (PrototypeAttributes.check .both true steps)
    return kind
  if let some steps := PrototypeBoundary.parse ts then
    if kind = "prototypeChange" && PrototypeBoundary.check .both false steps then
      return "prototypeBoundary"
    if kind = "prototypeAccessor" && PrototypeBoundary.check .both true steps then
      return "prototypeBoundaryLegacy"
  let p ← PrototypeChange.parse ts
  match kind with
  | "prototypeChange" => guard (PrototypeChange.check .both false p)
  | "prototypeAccessor" => guard (PrototypeChange.check .both true p)
  | _ => none
  return kind

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let .ok (.arr #[.str id, .str kind, .str header, .str body]) := Lean.Json.parse line
      | throw (IO.userError "invalid input")
    if let some profile := select kind header body then
      IO.println (Lean.Json.arr #[.str profile, .str id]).compress
