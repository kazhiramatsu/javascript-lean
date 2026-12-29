import Test262BufferMove
import Test262BufferSpecies
import Test262BufferSlice
import Test262BufferView
import Test262BufferBuild
import Test262BufferTarget
import Test262BufferIndex
import Test262Uint8Hex
import Test262Uint8Guard
import Test262Uint8Brand
import Test262Uint8Encode
import Test262Uint8Decode
import Test262Uint8Options
import Test262Uint8Factory
import Test262Uint8Limit
import Test262BufferMeta
import Test262BufferSlots
import Test262BufferBoundary
import Test262BufferAttempt
import Lean.Data.Json

set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
open JsProof.Test262 JsProof.Values

private def bufferSlotsCandidate (detached : Bool) (body : String) : Bool :=
  match BufferSlots.lex body with
  | .error _ => false
  | .ok ts =>
    match BufferSlots.parse ts with
    | some p => BufferSlots.approved detached p
    | none => false

private def bufferBoundaryCandidate (unresolved : Bool) (body : String) : Bool :=
  match BufferBoundary.lex body with
  | .error _ => false
  | .ok ts =>
    match BufferBoundary.parse ts with
    | some p => BufferBoundary.approved unresolved p
    | none => false

private def bufferAttemptCandidate (detached : Bool) (body : String) : Bool :=
  match BufferAttempt.lex body with
  | .error _ => false
  | .ok ts =>
    match BufferAttempt.parse ts with
    | some p => BufferAttempt.approved detached p
    | none => false

private def choose (kind header body : String) : Option String :=
  match kind.splitOn "/" with
  | ["bufferMove"] => do
    guard (headerOK header)
    let .ok ts := BufferMove.lex body | none
    let p ← BufferMove.parse ts
    guard (BufferMove.check p)
    return kind
  | ["bufferSpecies"] => do
    guard (headerOK header)
    let .ok ts := BufferSpecies.lex body | none
    let p ← BufferSpecies.parse ts
    guard (BufferSpecies.check p)
    return kind
  | ["bufferSlice"] => do
    guard (headerOK header)
    let .ok ts := BufferSlice.lex body | none
    let p ← BufferSlice.parse ts
    guard (BufferSlice.check p)
    return kind
  | ["bufferView"] | ["bufferViewTyped"] => do
    guard (headerOK header)
    let .ok ts := BufferView.lex body | none
    let p ← BufferView.parse ts
    guard (BufferView.approved (kind == "bufferViewTyped") p)
    return kind
  | ["bufferBuild"] => do
    guard (headerOK header)
    let .ok ts := BufferBuild.lex body | none
    let p ← BufferBuild.parse ts
    guard (BufferBuild.check p)
    return kind
  | ["bufferTarget"] | ["bufferTargetEmpty"] => do
    guard (headerOK header)
    let .ok ts := BufferTarget.lex body | none
    let p ← BufferTarget.parse ts
    guard (BufferTarget.approved (kind == "bufferTargetEmpty") p)
    return kind
  | ["bufferIndex"] => do
    guard (headerOK header)
    let .ok ts := BufferIndex.lex body | none
    let p ← BufferIndex.parse ts
    guard (BufferIndex.check p)
    return kind
  | ["uint8Hex"] | ["uint8HexArray"] => do
    guard (headerOK header)
    let .ok ts := Uint8Hex.lex body | none
    let p ← Uint8Hex.parse ts
    guard (Uint8Hex.approved (kind == "uint8HexArray") p)
    return kind
  | ["uint8Guard"] | ["uint8GuardConstructor"] | ["uint8GuardDetach"] => do
    guard (headerOK header)
    let .ok ts := Uint8Guard.lex body | none
    let p ← Uint8Guard.parse ts
    guard (Uint8Guard.approved (if kind == "uint8GuardConstructor" then .constructor else if kind == "uint8GuardDetach" then .detach else .string) p)
    return kind
  | ["uint8Brand"] => do
    guard (headerOK header)
    let .ok ts := Uint8Brand.lex body | none
    let p ← Uint8Brand.parse ts
    guard (Uint8Brand.approved p)
    return kind
  | ["uint8Encode"] => do
    guard (headerOK header)
    let .ok ts := Uint8Encode.lex body | none
    let p ← Uint8Encode.parse ts
    guard (Uint8Encode.approved p)
    return kind
  | ["uint8Decode"] | ["uint8DecodeArray"] => do
    guard (headerOK header)
    let .ok ts := Uint8Decode.lex body | none
    let p ← Uint8Decode.parse ts
    guard (Uint8Decode.approved (kind == "uint8DecodeArray") p)
    return kind
  | ["uint8Options"] => do
    guard (headerOK header)
    let .ok ts := Uint8Options.lex body | none
    let p ← Uint8Options.parse ts
    guard (Uint8Options.approved p)
    return kind
  | ["uint8Factory"] => do
    guard (headerOK header)
    let .ok ts := Uint8Factory.lex body | none
    let p ← Uint8Factory.parse ts
    guard (Uint8Factory.approved p)
    return kind
  | ["uint8Limit"] => do
    guard (headerOK header)
    let .ok ts := Uint8Limit.lex body | none
    let p ← Uint8Limit.parse ts
    guard (Uint8Limit.approved p)
    return kind
  | ["bufferMeta"] | ["bufferMetaProperties"] => do
    guard (headerOK header)
    let .ok ts := BufferMeta.lex body | none
    let p ← BufferMeta.parse ts
    guard (BufferMeta.approved (kind == "bufferMetaProperties") p)
    return kind
  | ["bufferSlots"] | ["bufferSlotsDetach"] => do
    guard (headerOK header)
    guard (bufferSlotsCandidate (kind == "bufferSlotsDetach") body)
    return kind
  | ["bufferResize"] | ["bufferUnbound"] => do
    guard (headerOK header)
    guard (bufferBoundaryCandidate (kind == "bufferUnbound") body)
    return kind
  | ["bufferAttempt"] | ["bufferAttemptDetach"] => do
    guard (headerOK header)
    guard (bufferAttemptCandidate (kind == "bufferAttemptDetach") body)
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
