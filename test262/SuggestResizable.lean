import Test262TypedRABCallback
import Test262TypedRABIterator
import Test262TypedRABAttempt
import Test262TypedViewLength
import Test262TypedRABStableStage
import Test262TypedRABLocateStage
import Test262TypedRABViewsStage
import Test262TypedRABResultStage
import Test262TypedRABAt
import Test262TypedRABWindowStage
import Test262TypedRABLength
import Test262TypedRABProbe
import Test262TypedRABProbeSingle
import Test262TypedRABFloat
import Test262TypedRABBackward
import Test262TypedRABRestored
import Test262TypedRABPrototype
import Test262TypedRABExhausted
import Lean.Data.Json

set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
open JsProof.Test262 JsProof.Values

private def typedRABCallbackCandidate (body : String) : Bool :=
  match TypedRABCallback.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedRABCallback.parse ts with
    | some p => TypedRABCallback.verify p
    | none => false

private def typedRABIteratorCandidate (body : String) : Bool :=
  match TypedRABIterator.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedRABIterator.parse ts with
    | some p => TypedRABIterator.verify p
    | none => false

private def typedRABAttemptCandidate (body : String) : Bool :=
  match TypedRABAttempt.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedRABAttempt.parse ts with
    | some p => TypedRABAttempt.verify p
    | none => false

private def typedViewLengthCandidate (body : String) : Bool :=
  match TypedViewLength.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedViewLength.parse ts with
    | some p => TypedViewLength.verify p
    | none => false

private def typedRABStableCandidate (body : String) : Bool :=
  match TypedRABStable.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedRABStable.parse ts with
    | some p => TypedRABStable.verify false p
    | none => false

private def typedRABStableArrayCandidate (body : String) : Bool :=
  match TypedRABStable.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedRABStable.parse ts with
    | some p => TypedRABStable.verify true p
    | none => false

private def typedRABLocateCandidate (body : String) : Bool :=
  match TypedRABLocate.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedRABLocate.parse ts with
    | some p => p.both
    | none => false

private def typedRABViewsCandidate (body : String) : Bool :=
  match TypedRABViews.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedRABViews.parse ts with
    | some p => p.both
    | none => false

private def typedRABResultCandidate (body : String) : Bool :=
  match TypedRABResult.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedRABResult.parse ts with
    | some p => TypedRABResult.verify p
    | none => false

private def typedRABAtCandidate (body : String) : Bool :=
  match TypedRABAt.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedRABAt.parse ts with
    | some p => TypedRABAt.verify p
    | none => false

private def typedRABWindowCandidate (body : String) : Bool :=
  match TypedRABWindow.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedRABWindow.parse ts with
    | some p => TypedRABWindow.verify p
    | none => false

private def typedRABLengthCandidateAs (tracking : Bool) (body : String) : Bool :=
  match TypedRABLength.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedRABLength.parse ts with
    | some p => p.tracking == tracking && TypedRABLength.verify p
    | none => false


private def typedRABLengthCandidate := typedRABLengthCandidateAs false
private def typedRABTrackingCandidate := typedRABLengthCandidateAs true

private def typedRABProbeCandidate (body : String) : Bool :=
  match TypedRABProbe.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedRABProbe.parse ts with
    | some p => TypedRABProbe.verify p
    | none => false

private def typedRABProbeSingleCandidateAs (helper : Bool) (body : String) : Bool :=
  match TypedRABProbe.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedRABProbe.Single.parse ts with
    | some p => p.helper == helper && TypedRABProbe.Single.verify p
    | none => false


private def typedRABProbeDirectCandidate := typedRABProbeSingleCandidateAs false
private def typedRABProbeHelpersCandidate := typedRABProbeSingleCandidateAs true

private def typedRABFloatCandidate (body : String) : Bool :=
  match TypedRABFloat.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedRABFloat.parse ts with
    | some p => TypedRABFloat.verify p
    | none => false

private def typedRABBackwardCandidate (body : String) : Bool :=
  match TypedRABBackward.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedRABBackward.parse ts with
    | some p => TypedRABBackward.verify p
    | none => false

private def typedRABRestoredCandidate (body : String) : Bool :=
  match TypedRABRestored.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedRABRestored.parse ts with
    | some p => TypedRABRestored.verify p
    | none => false

private def typedRABPrototypeCandidate (body : String) : Bool :=
  match TypedRABPrototype.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedRABPrototype.parse ts with
    | some p => TypedRABPrototype.verify p
    | none => false

private def typedRABExhaustedCandidate (body : String) : Bool :=
  match TypedRABExhausted.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedRABExhausted.parse ts with
    | some p => TypedRABExhausted.verify p
    | none => false

private def choose (kind header body : String) : Option String :=
  match kind.splitOn "/" with
  | ["typedRABCallback"] => do
    guard (headerOK header)
    guard (typedRABCallbackCandidate body)
    return kind
  | ["typedRABIterator"] => do
    guard (headerOK header)
    guard (typedRABIteratorCandidate body)
    return kind
  | ["typedAttempt"] => do
    guard (headerOK header)
    guard (typedRABAttemptCandidate body)
    return kind
  | ["typedViewLength"] => do
    guard (headerOK header)
    guard (typedViewLengthCandidate body)
    return kind
  | ["typedRABStable"] => do
    guard (headerOK header)
    guard (typedRABStableCandidate body)
    return kind
  | ["typedRABStableArray"] => do
    guard (headerOK header)
    guard (typedRABStableArrayCandidate body)
    return kind
  | ["typedRABLocate"] => do
    guard (headerOK header)
    guard (typedRABLocateCandidate body)
    return kind
  | ["typedRABViews"] => do
    guard (headerOK header)
    guard (typedRABViewsCandidate body)
    return kind
  | ["typedRABResult"] => do
    guard (headerOK header)
    guard (typedRABResultCandidate body)
    return kind
  | ["typedRABAt"] => do
    guard (headerOK header)
    guard (typedRABAtCandidate body)
    return kind
  | ["typedRABWindow"] => do
    guard (headerOK header)
    guard (typedRABWindowCandidate body)
    return kind
  | ["typedRABLength"] => do
    guard (headerOK header)
    guard (typedRABLengthCandidate body)
    return kind
  | ["typedRABTracking"] => do
    guard (headerOK header)
    guard (typedRABTrackingCandidate body)
    return kind
  | ["typedRABProbe"] => do
    guard (headerOK header)
    guard (typedRABProbeCandidate body)
    return kind
  | ["typedRABProbeDirect"] => do
    guard (headerOK header)
    guard (typedRABProbeDirectCandidate body)
    return kind
  | ["typedRABProbeHelpers"] => do
    guard (headerOK header)
    guard (typedRABProbeHelpersCandidate body)
    return kind
  | ["typedRABFloat"] => do
    guard (headerOK header)
    guard (typedRABFloatCandidate body)
    return kind
  | ["typedRABBackward"] => do
    guard (headerOK header)
    guard (typedRABBackwardCandidate body)
    return kind
  | ["typedRABRestored"] => do
    guard (headerOK header)
    guard (typedRABRestoredCandidate body)
    return kind
  | ["typedRABPrototype"] => do
    guard (headerOK header)
    guard (typedRABPrototypeCandidate body)
    return kind
  | ["typedRABExhausted"] => do
    guard (headerOK header)
    guard (typedRABExhaustedCandidate body)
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
