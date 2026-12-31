import Test262TemporalReplica
import Test262TemporalFactoryDefaults
import Test262TemporalEarlyFields
import Test262TemporalRelativeShape
import Test262TemporalRelativeCalendar
import Test262TemporalRelativeType
import Test262TemporalAnchorRequired
import Test262TemporalDurationOrder
import Test262TemporalCalendarOrder
import Test262TemporalBinaryDuration
import Test262TemporalSubsecondShift
import Test262TemporalDurationExcess
import Test262TemporalDurationExactSum
import Test262TemporalDurationRoundedSum
import Test262TemporalCalendarSum
import Test262TemporalStringSum
import Test262TemporalDurationPeak
import Test262TemporalInstantInput
import Test262TemporalInstantBounds
import Lean.Data.Json

set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 28000
open JsProof.Test262 JsProof.Values

private def choose (kind header body : String) : Option String :=
  match kind.splitOn "/" with
  | ["temporalReplica"] | ["temporalReplicaHelper"] => do
    guard (headerOK header)
    let .ok ts := TemporalReplica.lexAll body | none
    let p ← TemporalReplica.parse ts
    guard (p.expect.usesHelper == (kind == "temporalReplicaHelper"))
    guard (TemporalReplica.check p)
    return kind
  | ["temporalFactoryDefaults"] | ["temporalFactoryDefaultsHelper"] => do
    guard (headerOK header)
    let .ok ts := TemporalFactoryDefaults.lexAll body | none
    let p ← TemporalFactoryDefaults.parse ts
    guard (p.helper == (kind == "temporalFactoryDefaultsHelper"))
    guard (TemporalFactoryDefaults.check p)
    return kind
  | ["temporalEarlyFields"] => do
    guard (headerOK header)
    let .ok ts := TemporalEarlyFields.lexAll body | none
    let p ← TemporalEarlyFields.parse ts
    guard (TemporalEarlyFields.check p)
    return kind
  | ["temporalRelativeShape"] => do
    guard (headerOK header)
    let .ok ts := TemporalRelativeShape.lexAll body | none
    let p ← TemporalRelativeShape.parse ts
    guard (TemporalRelativeShape.check p)
    return kind
  | ["temporalRelativeCalendar"] => do
    guard (headerOK header)
    let .ok ts := TemporalRelativeCalendar.lexAll body | none
    let p ← TemporalRelativeCalendar.parse ts
    guard (TemporalRelativeCalendar.check p)
    return kind
  | ["temporalRelativeType"] => do
    guard (headerOK header)
    let .ok ts := TemporalRelativeType.lexAll body | none
    let p ← TemporalRelativeType.parse ts
    guard (TemporalRelativeType.check p)
    return kind
  | ["temporalAnchorRequired"] => do
    guard (headerOK header)
    let .ok ts := TemporalAnchorRequired.lexAll body | none
    let p ← TemporalAnchorRequired.parse ts
    guard (TemporalAnchorRequired.check p)
    return kind
  | ["temporalDurationOrder"] => do
    guard (headerOK header)
    let .ok ts := TemporalDurationOrder.lexAll body | none
    let p ← TemporalDurationOrder.parse ts
    guard (TemporalDurationOrder.check p)
    return kind
  | ["temporalCalendarOrder"] => do
    guard (headerOK header)
    let .ok ts := TemporalCalendarOrder.lexAll body | none
    let p ← TemporalCalendarOrder.parse ts
    guard (TemporalCalendarOrder.check p)
    return kind
  | ["temporalBinaryDuration"] => do
    guard (headerOK header)
    let .ok ts := TemporalBinaryDuration.lexAll body | none
    let p ← TemporalBinaryDuration.parse ts
    guard (TemporalBinaryDuration.check p)
    return kind
  | ["temporalSubsecondShift"] | ["temporalSubsecondShiftPlain"] => do
    guard (headerOK header)
    let .ok ts := TemporalSubsecondShift.lexAll body | none
    let p ← TemporalSubsecondShift.parse ts
    guard ((TemporalSubsecondShift.Read.helper p.family).isSome == (kind == "temporalSubsecondShiftPlain"))
    guard (TemporalSubsecondShift.check p)
    return kind
  | ["temporalDurationExcess"] => do
    guard (headerOK header)
    let .ok ts := TemporalDurationExcess.lexAll body | none
    let p ← TemporalDurationExcess.parse ts
    guard (TemporalDurationExcess.check p)
    return kind
  | ["temporalDurationExactSum"] => do
    guard (headerOK header)
    let .ok ts := TemporalDurationExactSum.lexAll body | none
    let p ← TemporalDurationExactSum.parse ts
    guard (TemporalDurationExactSum.check p)
    return kind
  | ["temporalDurationRoundedSum"] => do
    guard (headerOK header)
    let .ok ts := TemporalDurationRoundedSum.lexAll body | none
    let p ← TemporalDurationRoundedSum.parse ts
    guard (TemporalDurationRoundedSum.check p)
    return kind
  | ["temporalCalendarSum"] => do
    guard (headerOK header)
    let .ok ts := TemporalCalendarSum.lexAll body | none
    let p ← TemporalCalendarSum.parse ts
    guard (TemporalCalendarSum.check p)
    return kind
  | ["temporalStringSum"] => do
    guard (headerOK header)
    let .ok ts := TemporalStringSum.lexAll body | none
    let p ← TemporalStringSum.parse ts
    guard (TemporalStringSum.check p)
    return kind
  | ["temporalDurationPeak"] => do
    guard (headerOK header)
    let .ok ts := TemporalDurationPeak.lexAll body | none
    let p ← TemporalDurationPeak.parse ts
    guard (TemporalDurationPeak.check p)
    return kind
  | ["temporalInstantInput"] => do
    guard (headerOK header)
    let .ok ts := TemporalInstantInput.lexAll body | none
    let p ← TemporalInstantInput.parse ts
    guard (TemporalInstantInput.check p)
    return kind
  | ["temporalInstantBounds"] => do
    guard (headerOK header)
    let .ok ts := TemporalInstantBounds.lexAll body | none
    let p ← TemporalInstantBounds.parse ts
    guard (TemporalInstantBounds.check p)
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
