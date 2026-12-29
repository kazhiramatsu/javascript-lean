import Test262AsyncDispose
import Lean.Data.Json

set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
open JsProof.Test262 JsProof.Values

private def choose (kind header body : String) : Option String :=
  match kind.splitOn "/" with
  | ["asyncDisposeSurface"] => do
    guard (headerOK header)
    let .ok ts := AsyncDispose.lexAll body | none
    let xs ← AsyncDispose.parse ts
    guard (AsyncDispose.verify .surface xs)
    return kind
  | ["asyncDisposeDescriptor"] => do
    guard (headerOK header)
    let .ok ts := AsyncDispose.lexAll body | none
    let xs ← AsyncDispose.parse ts
    guard (AsyncDispose.verify .descriptor xs)
    return kind
  | ["asyncDisposeReturn"] => do
    guard (headerOK header)
    let .ok ts := AsyncDispose.lexAll body | none
    let xs ← AsyncDispose.parse ts
    guard (AsyncDispose.verify .request xs)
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
