import Test262TypedCallback
import Test262TypedCallbackGate
import Test262TypedCallbackExtra
import Test262TypedCallbackThis
import Test262TypedCallbackLength
import Test262TypedCallbackCount
import Test262TypedCallbackChange
import Test262TypedCallbackDetach
import Test262TypedPredicateDetach
import Test262TypedCallbackPredicate
import Test262TypedSpeciesGate
import Test262TypedSpeciesDefault
import Test262TypedSpeciesInherited
import Test262TypedSpeciesResize
import Test262TypedSpeciesCount
import Test262TypedSpeciesIdentity
import Lean.Data.Json

set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
open JsProof.Test262 JsProof.Values

private def typedCallbackCandidate (body : String) : Bool :=
  match TypedCallback.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedCallback.parse ts with
    | some p => TypedCallback.verify p
    | none => false

private def typedCallbackGateCandidate (body : String) : Bool :=
  match TypedCallbackGate.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedCallbackGate.parse ts with
    | some p => TypedCallbackGate.verify p
    | none => false

private def typedCallbackExtraCandidate (body : String) : Bool :=
  match TypedCallbackExtra.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedCallbackExtra.parse ts with
    | some p => TypedCallbackExtra.verify p
    | none => false

private def typedCallbackThisStrictCandidate (body : String) : Bool :=
  match TypedCallbackThis.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedCallbackThis.parse ts with
    | some p => TypedCallbackThis.verify true p
    | none => false

private def typedCallbackThisSloppyCandidate (body : String) : Bool :=
  match TypedCallbackThis.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedCallbackThis.parse ts with
    | some p => TypedCallbackThis.verify false p
    | none => false

private def typedCallbackLengthCandidate (body : String) : Bool :=
  match TypedCallbackLength.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedCallbackLength.parse ts with
    | some p => TypedCallbackLength.verify p
    | none => false

private def typedCallbackCountCandidate (body : String) : Bool :=
  match TypedCallbackCount.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedCallbackCount.parse ts with
    | some p => TypedCallbackCount.verify p
    | none => false

private def typedCallbackChangeCandidate (body : String) : Bool :=
  match TypedCallbackChange.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedCallbackChange.parse ts with
    | some p => TypedCallbackChange.verify p
    | none => false

private def typedCallbackDetachCandidate (body : String) : Bool :=
  match TypedCallbackDetach.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedCallbackDetach.parse ts with
    | some p => TypedCallbackDetach.verify p
    | none => false

private def typedPredicateDetachCandidate (body : String) : Bool :=
  match TypedPredicateDetach.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedPredicateDetach.parse ts with
    | some p => TypedPredicateDetach.verify p
    | none => false

private def typedCallbackPredicateCandidate (body : String) : Bool :=
  match TypedCallbackPredicate.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedCallbackPredicate.parse ts with
    | some p => TypedCallbackPredicate.verify p
    | none => false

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

private def choose (kind header body : String) : Option String :=
  match kind.splitOn "/" with
  | ["typedCallback"] => do
    guard (headerOK header)
    guard (typedCallbackCandidate body)
    return kind
  | ["typedCallbackGate"] => do
    guard (headerOK header)
    guard (typedCallbackGateCandidate body)
    return kind
  | ["typedCallbackExtra"] => do
    guard (headerOK header)
    guard (typedCallbackExtraCandidate body)
    return kind
  | ["typedCallbackThisStrict"] => do
    guard (headerOK header)
    guard (typedCallbackThisStrictCandidate body)
    return kind
  | ["typedCallbackThisSloppy"] => do
    guard (headerOK header)
    guard (typedCallbackThisSloppyCandidate body)
    return kind
  | ["typedCallbackLength"] => do
    guard (headerOK header)
    guard (typedCallbackLengthCandidate body)
    return kind
  | ["typedCallbackCount"] => do
    guard (headerOK header)
    guard (typedCallbackCountCandidate body)
    return kind
  | ["typedCallbackChange"] => do
    guard (headerOK header)
    guard (typedCallbackChangeCandidate body)
    return kind
  | ["typedCallbackDetach"] => do
    guard (headerOK header)
    guard (typedCallbackDetachCandidate body)
    return kind
  | ["typedPredicateDetach"] => do
    guard (headerOK header)
    guard (typedPredicateDetachCandidate body)
    return kind
  | ["typedCallbackPredicate"] => do
    guard (headerOK header)
    guard (typedCallbackPredicateCandidate body)
    return kind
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
