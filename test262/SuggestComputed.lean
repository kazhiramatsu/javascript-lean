import Test262ComputedAsync
import Test262ComputedPower
import Test262AccessorCapture
import Test262ComputedOrder
import Test262ComputedReserved
import Test262ComputedAccess
import Test262ComputedHome
import Test262ComputedCoerce
import Test262ComputedNumeric
import Lean.Data.Json

set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
open JsProof.Test262 JsProof.Values

private def computedAsyncCandidate (body : String) : Bool :=
  match ComputedAsync.lex body with
  | .error _ => false
  | .ok ts =>
    match ComputedAsync.parse ts with
    | some p => ComputedAsync.check p
    | none => false

private def computedPowerCandidate (body : String) : Bool :=
  match ComputedPower.lex body with
  | .error _ => false
  | .ok ts =>
    match ComputedPower.parse ts with
    | some p => ComputedPower.check p
    | none => false

private def accessorCaptureCandidate (body : String) : Bool :=
  match AccessorCapture.lex body with
  | .error _ => false
  | .ok ts =>
    match AccessorCapture.parse ts with
    | some p => AccessorCapture.check p
    | none => false

private def computedOrderCandidate (body : String) : Bool :=
  match ComputedOrder.lex body with
  | .error _ => false
  | .ok ts =>
    match ComputedOrder.parse ts with
    | some p => ComputedOrder.check p
    | none => false

private def computedReservedCandidate (body : String) : Bool :=
  match ComputedReserved.lex body with
  | .error _ => false
  | .ok ts =>
    match ComputedReserved.parse ts with
    | some p => ComputedReserved.check p
    | none => false

private def computedAccessCandidate (body : String) : Bool :=
  match ComputedAccess.lex body with
  | .error _ => false
  | .ok ts =>
    match ComputedAccess.parse ts with
    | some p => ComputedAccess.check p
    | none => false

private def computedHomeCandidate (body : String) : Bool :=
  match ComputedHome.lex body with
  | .error _ => false
  | .ok ts =>
    match ComputedHome.parse ts with
    | some p => ComputedHome.check p
    | none => false

private def computedCoerceCandidate (body : String) : Bool :=
  match ComputedCoerce.lex body with
  | .error _ => false
  | .ok ts =>
    match ComputedCoerce.parse ts with
    | some p => ComputedCoerce.check p
    | none => false

private def computedNumericCandidate (body : String) : Bool :=
  match ComputedNumeric.lex body with
  | .error _ => false
  | .ok ts =>
    match ComputedNumeric.parse ts with
    | some p => ComputedNumeric.check p
    | none => false

private def choose (kind header body : String) : Option String :=
  match kind.splitOn "/" with
  | ["computedAsync"] => do
    guard (headerOK header)
    guard (computedAsyncCandidate body)
    return kind
  | ["computedPower"] => do
    guard (headerOK header)
    guard (computedPowerCandidate body)
    return kind
  | ["accessorCapture"] => do
    guard (headerOK header)
    guard (accessorCaptureCandidate body)
    return kind
  | ["computedOrder"] => do
    guard (headerOK header)
    guard (computedOrderCandidate body)
    return kind
  | ["computedReserved"] => do
    guard (headerOK header)
    guard (computedReservedCandidate body)
    return kind
  | ["computedAccess"] => do
    guard (headerOK header)
    guard (computedAccessCandidate body)
    return kind
  | ["computedHome"] => do
    guard (headerOK header)
    guard (computedHomeCandidate body)
    return kind
  | ["computedCoerce"] => do
    guard (headerOK header)
    guard (computedCoerceCandidate body)
    return kind
  | ["computedNumeric"] => do
    guard (headerOK header)
    guard (computedNumericCandidate body)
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
