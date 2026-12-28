import Test262TypedCtorProto
import Test262TypedCtorRealm
import Test262TypedCtorNew
import Test262TypedCtorBuffer
import Test262TypedCtorDetach
import Test262TypedCtorIndex
import Lean.Data.Json

set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
open JsProof.Test262 JsProof.Values

private def typedCtorProtoCandidate (body : String) : Bool :=
  match TypedCtorProto.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedCtorProto.parse ts with
    | some p => TypedCtorProto.verify p
    | none => false

private def typedCtorRealmCandidate (body : String) : Bool :=
  match TypedCtorRealm.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedCtorRealm.parse ts with
    | some p => TypedCtorRealm.verify p
    | none => false

private def typedCtorNewCandidate (body : String) : Bool :=
  match TypedCtorNew.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedCtorNew.parse ts with
    | some p => TypedCtorNew.verify p
    | none => false

private def typedCtorBufferCandidate (body : String) : Bool :=
  match TypedCtorBuffer.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedCtorBuffer.parse ts with
    | some p => TypedCtorBuffer.verify p
    | none => false

private def typedCtorDetachCandidate (body : String) : Bool :=
  match TypedCtorDetach.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedCtorDetach.parse ts with
    | some p => TypedCtorDetach.verify p
    | none => false

private def typedCtorIndexCandidate (body : String) : Bool :=
  match TypedCtorIndex.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedCtorIndex.parse ts with
    | some p => TypedCtorIndex.verify p
    | none => false

private def choose (kind header body : String) : Option String :=
  match kind.splitOn "/" with
  | ["typedCtorProto"] => do
    guard (headerOK header)
    guard (typedCtorProtoCandidate body)
    return kind
  | ["typedCtorRealm"] => do
    guard (headerOK header)
    guard (typedCtorRealmCandidate body)
    return kind
  | ["typedCtorNew"] => do
    guard (headerOK header)
    guard (typedCtorNewCandidate body)
    return kind
  | ["typedCtorBuffer"] => do
    guard (headerOK header)
    guard (typedCtorBufferCandidate body)
    return kind
  | ["typedCtorDetach"] => do
    guard (headerOK header)
    guard (typedCtorDetachCandidate body)
    return kind
  | ["typedCtorIndex"] => do
    guard (headerOK header)
    guard (typedCtorIndexCandidate body)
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
