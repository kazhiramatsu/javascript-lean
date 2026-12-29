import Test262AsyncAtomicAgent
import Test262AsyncAtomicFast
import Test262AsyncAtomicExpiry
import Test262AsyncAtomicBoundary
import Lean.Data.Json

set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
open JsProof.Test262 JsProof.Values

private def asyncAtomicAgentCandidate (body : String) : Bool :=
  match AsyncAtomicAgent.lex body with
  | .error _ => false
  | .ok ts =>
    match AsyncAtomicAgent.parse ts with
    | some p => AsyncAtomicAgent.check p
    | none => false

private def asyncAtomicFastCandidate (body : String) : Bool :=
  match AsyncAtomicFast.lex body with
  | .error _ => false
  | .ok ts =>
    match AsyncAtomicFast.parse ts with
    | some p => AsyncAtomicFast.check p
    | none => false

private def asyncAtomicExpiryCandidate (body : String) : Bool :=
  match AsyncAtomicExpiry.lex body with
  | .error _ => false
  | .ok ts =>
    match AsyncAtomicExpiry.parse ts with
    | some p => AsyncAtomicExpiry.check p
    | none => false

private def asyncAtomicBoundaryCandidate (body : String) : Bool :=
  match AsyncAtomicBoundary.lex body with
  | .error _ => false
  | .ok ts =>
    match AsyncAtomicBoundary.parse ts with
    | some p => AsyncAtomicBoundary.check p
    | none => false

private def choose (kind header body : String) : Option String :=
  match kind.splitOn "/" with
  | ["asyncAtomicAgent"] => do
    guard (headerOK header)
    guard (asyncAtomicAgentCandidate body)
    return kind
  | ["asyncAtomicFast"] => do
    guard (headerOK header)
    guard (asyncAtomicFastCandidate body)
    return kind
  | ["asyncAtomicExpiry"] => do
    guard (headerOK header)
    guard (asyncAtomicExpiryCandidate body)
    return kind
  | ["asyncAtomicBoundary"] => do
    guard (headerOK header)
    guard (asyncAtomicBoundaryCandidate body)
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
