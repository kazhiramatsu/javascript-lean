import Test262KeyedResume
import Test262KeyedResumeMetadata
import Lean.Data.Json

set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
open JsProof.Test262 JsProof.Values

private def choose (kind header body : String) : Option String :=
  match kind.splitOn "/" with
  | ["keyedResume"] => do
    guard (headerOK header)
    let .ok ts := KeyedResume.lexAll body | none
    let xs ← KeyedResume.parse ts
    guard (KeyedResume.verify xs)
    return kind
  | ["keyedResumeMetadata"] => do
    guard (headerOK header)
    let .ok ts := KeyedResumeMetadata.lexAll body | none
    let xs ← KeyedResumeMetadata.parse ts
    guard (KeyedResumeMetadata.verify xs)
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
