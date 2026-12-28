import Test262RegExpIdentifierError
import Test262RegExpNameAccess
import Test262RegExpNameMatch
import Lean.Data.Json

set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
open JsProof.Test262 JsProof.Values

private def choose (kind header body : String) : Option String :=
  match kind.splitOn "/" with
  | ["regExpPropertyName"] => do
    guard (headerOK header)
    if let .ok ts := RegExpNameMatch.lexAll body then
      if let some p := RegExpNameMatch.parse ts then
        if RegExpNameMatch.check p then return "regExpNameMatch"
    if let .ok ts := RegExpNameAccess.lexAll body then
      if let some p := RegExpNameAccess.parse ts then
        if RegExpNameAccess.check p then return "regExpNameAccess"
    if let .ok ts := RegExpIdentifierError.lexAll body then
      if let some p := RegExpIdentifierError.parse ts then
        if RegExpIdentifierError.check p then return "regExpIdentifierError"
    none
  | _ => none

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let .ok (.arr #[.str id, .str kind, .str header, .str body]) := Lean.Json.parse line
      | throw (IO.userError "invalid input")
    if let some profile := choose kind header body then
      IO.println (Lean.Json.arr #[.str profile, .str id]).compress
