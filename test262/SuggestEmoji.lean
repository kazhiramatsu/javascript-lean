import Test262StringCasePlane
import Test262StringCasePoint
import Test262EmojiSets
import Lean.Data.Json

set_option Elab.async false
set_option maxRecDepth 32000
open JsProof.Test262

private def choose (kind header body : String) : Option String := do
  guard (headerOK header)
  if kind == "stringCasePlane" then
    guard (StringCasePlane.candidate body)
    return kind
  if kind == "stringCasePoint" then
    let parts := StringCasePoint.partition body
    guard (parts.size == 564 && parts.all StringCasePoint.validate)
    return kind
  let edition ← match kind with
    | "emojiSets" => some JsProof.RegExp.Emoji.Edition.v16
    | "emojiSetsNew" => some JsProof.RegExp.Emoji.Edition.v17
    | _ => none
  guard (EmojiSets.candidate edition body)
  return kind

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let .ok (.arr #[.str id, .str kind, .str header, .str body]) := Lean.Json.parse line
      | throw (IO.userError "invalid input")
    if let some profile := choose kind header body then
      IO.println (Lean.Json.arr #[.str profile, .str id]).compress
