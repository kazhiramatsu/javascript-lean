import Test262EntryArray
import Test262EntrySequence
import Test262EntryFailure
import Lean.Data.Json

set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000

open JsProof.Test262

private def select (kind header body : String) : Option String := do
  guard (headerOK header)
  if let .ok seq := EntrySequence.lexAll body then
    if let some p := EntrySequence.parse seq then
      if kind = "entries" && EntrySequence.check .both false p then return "entrySequence"
      if kind = "entriesCompare" && EntrySequence.check .both true p then return "entrySequenceCompare"
  let .ok ts := SearchScripts.lexAll body | none
  if kind = "entries" then
    if let some p := EntryFailure.parse ts then
      if EntryFailure.check .both false p then return "entryFailure"
  if let some p := EntryArray.parse ts then
    match kind with
    | "entries" => if EntryArray.check .both false p then return "entryArray"
    | "entriesProperty" => if EntryArray.check .both true p then return "entryArrayHelper"
    | "entriesCompare" => if EntryArray.checkWith .both .compare p then return "entryArrayCompare"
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
