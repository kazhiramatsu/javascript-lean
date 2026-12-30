import Test262StringPointBulk
import Test262StringSplitEval
import Test262StringBraced
import Lean.Data.Json

set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
open JsProof.Test262 JsProof.Values

private def choose (kind header body : String) : Option String :=
  match kind.splitOn "/" with
  | ["stringPointBulk"] => do
    guard (headerOK header)
    let parts ← StringPointBulk.chunks body
    let p := parts.toList.map Prod.snd
    guard (StringPointBulk.check p)
    return kind
  | ["stringSplitEval"] => do
    guard (headerOK header)
    let parts ← StringSplitEval.chunks body
    let p := parts.toList.map Prod.snd
    guard (StringSplitEval.check p)
    return kind
  | ["stringBraced"] => do
    guard (headerOK header)
    let parts ← StringBraced.chunks body
    let p := parts.toList.map Prod.snd
    guard (StringBraced.check p)
    return kind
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
