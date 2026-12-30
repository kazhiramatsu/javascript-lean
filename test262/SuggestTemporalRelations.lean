import Test262TemporalStringSeries
import Test262TemporalRoundGuard
import Test262TemporalRelations
import Lean.Data.Json

set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 28000
open JsProof.Test262 JsProof.Values

private def choose (kind header body : String) : Option String :=
  match kind.splitOn "/" with
  | ["temporalStringSeries"] => do
    guard (headerOK header)
    let .ok ts := TemporalStringSeries.lexAll body | none
    let p ← TemporalStringSeries.parse ts
    guard (TemporalStringSeries.check false p)
    return kind
  | ["temporalStringSeriesHelper"] => do
    guard (headerOK header)
    let .ok ts := TemporalStringSeries.lexAll body | none
    let p ← TemporalStringSeries.parse ts
    guard (TemporalStringSeries.check true p)
    return kind
  | ["temporalRoundGuard"] => do
    guard (headerOK header)
    let .ok ts := TemporalRoundGuard.lexAll body | none
    let p ← TemporalRoundGuard.parse ts
    guard (TemporalRoundGuard.check p)
    return kind
  | ["temporalRelations"] => do
    guard (headerOK header)
    let .ok ts := TemporalRelations.lexAll body | none
    let p ← TemporalRelations.parse ts
    guard (TemporalRelations.check p)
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
