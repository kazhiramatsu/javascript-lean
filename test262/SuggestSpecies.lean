import Test262TypedSpeciesGate
import Test262TypedSpeciesDefault
import Test262TypedSpeciesInherited
import Test262TypedSpeciesResize
import Test262TypedSpeciesCount
import Test262TypedSpeciesIdentity
import Test262TypedSpeciesDestination
import Lean.Data.Json

set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
open JsProof.Test262 JsProof.Values

private def typedSpeciesGateCandidate (body : String) : Bool :=
  match TypedSpeciesGate.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedSpeciesGate.parse ts with
    | some p => TypedSpeciesGate.verify p
    | none => false

private def typedSpeciesDefaultCandidate (body : String) : Bool :=
  match TypedSpeciesDefault.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedSpeciesDefault.parse ts with
    | some p => TypedSpeciesDefault.verify p
    | none => false

private def typedSpeciesInheritedCandidate (body : String) : Bool :=
  match TypedSpeciesInherited.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedSpeciesInherited.parse ts with
    | some p => TypedSpeciesInherited.verify p
    | none => false

private def typedSpeciesResizeCandidate (body : String) : Bool :=
  match TypedSpeciesResize.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedSpeciesResize.parse ts with
    | some p => TypedSpeciesResize.verify p
    | none => false

private def typedSpeciesCountCandidate (body : String) : Bool :=
  match TypedSpeciesCount.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedSpeciesCount.parse ts with
    | some p => TypedSpeciesCount.verify p
    | none => false

private def typedSpeciesIdentityCandidate (body : String) : Bool :=
  match TypedSpeciesIdentity.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedSpeciesIdentity.parse ts with
    | some p => TypedSpeciesIdentity.verify p
    | none => false

private def typedSpeciesDestinationCandidate (body : String) : Bool :=
  match TypedSpeciesDestination.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedSpeciesDestination.parse ts with
    | some p => TypedSpeciesDestination.verify p
    | none => false

private def choose (kind header body : String) : Option String :=
  match kind.splitOn "/" with
  | ["typedSpeciesGate"] => do
    guard (headerOK header)
    guard (typedSpeciesGateCandidate body)
    return kind
  | ["typedSpeciesDefault"] => do
    guard (headerOK header)
    guard (typedSpeciesDefaultCandidate body)
    return kind
  | ["typedSpeciesInherited"] => do
    guard (headerOK header)
    guard (typedSpeciesInheritedCandidate body)
    return kind
  | ["typedSpeciesResize"] => do
    guard (headerOK header)
    guard (typedSpeciesResizeCandidate body)
    return kind
  | ["typedSpeciesCount"] => do
    guard (headerOK header)
    guard (typedSpeciesCountCandidate body)
    return kind
  | ["typedSpeciesIdentity"] => do
    guard (headerOK header)
    guard (typedSpeciesIdentityCandidate body)
    return kind
  | ["typedSpeciesDestination"] => do
    guard (headerOK header)
    guard (typedSpeciesDestinationCandidate body)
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
