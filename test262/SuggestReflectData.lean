import Test262ReflectData
import Lean.Data.Json

set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000

open JsProof.Test262

private def select (kind header body : String) : Option String := do
  guard (headerOK header)
  let .ok ts := SearchScripts.lexAll body | none
  if let some p := ReflectData.parse ts then
    match kind with
    | "reflectRead" => if ReflectData.check .both false p then return "reflectData"
    | "reflectReadProperty" => if ReflectData.check .both true p then return "reflectDataHelper"
    | "reflectReadCompare" => if ReflectData.checkWith .both .compare p then return "reflectDataCompare"
    | _ => pure ()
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
