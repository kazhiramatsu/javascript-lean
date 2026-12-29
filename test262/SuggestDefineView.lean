import Test262TypedFreeze
import Test262TypedDefineResize
import Test262TypedDefineSeries
import Lean.Data.Json

set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
open JsProof.Test262 JsProof.Values

private def choose (kind header body : String) : Option String :=
  match kind.splitOn "/" with
  | ["typedFreeze"] => do
    guard (headerOK header)
    let .ok ts := TypedFreeze.lexAll body | none
    let p ← TypedFreeze.parse ts
    guard (TypedFreeze.check p)
    return kind
  | ["typedDefineResize"] => do
    guard (headerOK header)
    let .ok ts := TypedDefineResize.lexAll body | none
    let p ← TypedDefineResize.parse ts
    guard (TypedDefineResize.check p)
    return kind
  | ["typedDefineSeries"] => do
    guard (headerOK header)
    let .ok ts := TypedDefineSeries.lexAll body | none
    let p ← TypedDefineSeries.parse ts
    guard (TypedDefineSeries.check p)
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
