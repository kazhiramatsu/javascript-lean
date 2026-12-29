import Test262GeneratorResource
import Lean.Data.Json

set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
open JsProof.Test262 JsProof.Values

private def choose (kind header body : String) : Option String :=
  match kind.splitOn "/" with
  | ["generatorResource"] => do
    guard (headerOK header)
    let .ok ts := GeneratorResource.lexAll body | none
    let xs ← GeneratorResource.parse ts
    guard (GeneratorResource.verify false xs)
    return kind
  | ["asyncGeneratorResource"] => do
    guard (headerOK header)
    let .ok ts := GeneratorResource.lexAll body | none
    let xs ← GeneratorResource.parse ts
    guard (GeneratorResource.verify true xs)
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
