import ReplayBasis
import Test262TemporalClock
import Test262TemporalRegion
import Test262TemporalOverride
import Test262TemporalZoneWrong
import Test262TemporalZone
import Test262TemporalNow
import FlowTemporalZoneFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "temporalNowSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalNow.lexAll body | throwError "unsupported temporalNow token"
  let some p := TemporalNow.parse ts | throwError "unsupported temporalNow program"
  return Lean.toExpr (ts,p)

elab "temporalZoneSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalZone.lexAll body | throwError "unsupported temporalZone token"
  let some p := TemporalZone.parse ts | throwError "unsupported temporalZone program"
  return Lean.toExpr (ts,p)

elab "temporalZoneWrongSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalZoneWrong.lexAll body | throwError "unsupported temporalZoneWrong token"
  let some p := TemporalZoneWrong.parse ts | throwError "unsupported temporalZoneWrong program"
  return Lean.toExpr (ts,p)

elab "temporalOverrideSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalOverride.lexAll body | throwError "unsupported temporalOverride token"
  let some p := TemporalOverride.parse ts | throwError "unsupported temporalOverride program"
  return Lean.toExpr (ts,p)

elab "temporalRegionSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalRegion.lexAll body | throwError "unsupported temporalRegion token"
  let some p := TemporalRegion.parse ts | throwError "unsupported temporalRegion program"
  return Lean.toExpr (ts,p)

elab "temporalClockSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalClock.lexAll body | throwError "unsupported temporalClock token"
  let some p := TemporalClock.parse ts | throwError "unsupported temporalClock program"
  return Lean.toExpr (ts,p)
