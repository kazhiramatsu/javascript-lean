import ReplayBasis
import FlowLinear
import JModelDataSlotTemporal
import Test262TemporalDelta
import Test262TemporalRound
import Test262TemporalRecord
import Test262TemporalWrong
import Test262TemporalNumeric
import Test262TemporalCalendar
import Test262TemporalEra
import Test262TemporalTypes
import Test262TemporalOptions
import Test262TemporalWall
import Test262TemporalLimits
import Test262TemporalOffset
import Test262TemporalText
import Test262TemporalInvalid
import Test262TemporalBrand
import Test262TemporalBuiltin
import Test262TemporalSurfaceRead
import Test262TemporalGetter
import Test262TemporalNew
import Test262TemporalProperty
import FlowTemporalPropertyFile
import FlowTemporalBrandFile
import FlowTemporalInvalidFile
import FlowTemporalBuiltinFile
import FlowTemporalNew
import FlowIntrinsicTemporalGetter
import FlowTemporalTypesFile
import FlowTemporalDeltaFile
import FlowTemporalTextFile
import FlowTemporalOptionsFile
import FlowTemporalCalendarFile
import FlowTemporalInfinityFile
import FlowTemporalRecordFile
import FlowTemporalNumericFile
import FlowTemporalWrongFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "temporalPropertySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := Source.lexAll body | throwError "unsupported temporalProperty token"
  let some p := TemporalMetadata.parse ts | throwError "unsupported temporalProperty program"
  return Lean.toExpr (ts,p)

elab "temporalConstructorSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := Arrow.lexAll body | throwError "unsupported temporalConstructor token"
  let some p := TemporalNew.parse ts | throwError "unsupported temporalConstructor program"
  return Lean.toExpr (ts,p)

elab "temporalGetterSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalGetter.lexAll body | throwError "unsupported temporalGetter token"
  let some p := TemporalGetter.parse ts | throwError "unsupported temporalGetter program"
  return Lean.toExpr (ts,p)

elab "temporalSurfaceSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalSurface.lexAll body | throwError "unsupported temporalSurface token"
  let some p := TemporalSurface.parse ts | throwError "unsupported temporalSurface program"
  return Lean.toExpr (ts,p)

elab "temporalBuiltinSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalBuiltin.lexAll body | throwError "unsupported temporalBuiltin token"
  let some p := TemporalBuiltin.parse ts | throwError "unsupported temporalBuiltin program"
  return Lean.toExpr (ts,p)

elab "temporalBrandSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalLex.lexAll body | throwError "unsupported temporalBrand token"
  let some p := TemporalBrand.parse ts | throwError "unsupported temporalBrand program"
  return Lean.toExpr (ts,p)

elab "temporalInvalidSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalInvalid.lexAll body | throwError "unsupported temporalInvalid token"
  let some p := TemporalInvalid.parse ts | throwError "unsupported temporalInvalid program"
  return Lean.toExpr (ts,p)

elab "temporalTextSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalText.lexAll body | throwError "unsupported temporalText token"
  let some p := TemporalText.parse ts | throwError "unsupported temporalText program"
  return Lean.toExpr (ts,p)

elab "temporalTextHelperSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalText.lexAll body | throwError "unsupported temporalTextHelper token"
  let some p := TemporalText.parse ts | throwError "unsupported temporalTextHelper program"
  return Lean.toExpr (ts,p)

elab "temporalOffsetSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalOffset.lexAll body | throwError "unsupported temporalOffset token"
  let some p := TemporalOffset.parse ts | throwError "unsupported temporalOffset program"
  return Lean.toExpr (ts,p)

elab "temporalOffsetHelperSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalOffset.lexAll body | throwError "unsupported temporalOffsetHelper token"
  let some p := TemporalOffset.parse ts | throwError "unsupported temporalOffsetHelper program"
  return Lean.toExpr (ts,p)

elab "temporalLimitsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalLimits.lexAll body | throwError "unsupported temporalLimits token"
  let some p := TemporalLimits.parse ts | throwError "unsupported temporalLimits program"
  return Lean.toExpr (ts,p)

elab "temporalWallSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalWall.lexAll body | throwError "unsupported temporalWall token"
  let some p := TemporalWall.parse ts | throwError "unsupported temporalWall program"
  return Lean.toExpr (ts,p)

elab "temporalOptionsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalOptions.lexAll body | throwError "unsupported temporalOptions token"
  let some p := TemporalOptions.parse ts | throwError "unsupported temporalOptions program"
  return Lean.toExpr (ts,p)

elab "temporalTypesSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalTypes.lexAll body | throwError "unsupported temporalTypes token"
  let some p := TemporalTypes.parse ts | throwError "unsupported temporalTypes program"
  return Lean.toExpr (ts,p)

elab "temporalInfinitySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalInfinity.lexAll body | throwError "unsupported temporalInfinity token"
  let some p := TemporalInfinity.parse ts | throwError "unsupported temporalInfinity program"
  return Lean.toExpr (ts,p)

elab "temporalEraSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalEra.lexAll body | throwError "unsupported temporalEra token"
  let some p := TemporalEra.parse ts | throwError "unsupported temporalEra program"
  return Lean.toExpr (ts,p)

elab "temporalCalendarSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalCalendar.lexAll body | throwError "unsupported temporalCalendar token"
  let some p := TemporalCalendar.parse ts | throwError "unsupported temporalCalendar program"
  return Lean.toExpr (ts,p)

elab "temporalNumericSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalNumeric.lexAll body | throwError "unsupported temporalNumeric token"
  let some p := TemporalNumeric.parse ts | throwError "unsupported temporalNumeric program"
  return Lean.toExpr (ts,p)

elab "temporalWrongSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalWrong.lexAll body | throwError "unsupported temporalWrong token"
  let some p := TemporalWrong.parse ts | throwError "unsupported temporalWrong program"
  return Lean.toExpr (ts,p)

elab "temporalRecordSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalRecord.lexAll body | throwError "unsupported temporalRecord token"
  let some p := TemporalRecord.parse ts | throwError "unsupported temporalRecord program"
  return Lean.toExpr (ts,p)

elab "temporalRecordHelperSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalRecord.lexAll body | throwError "unsupported temporalRecordHelper token"
  let some p := TemporalRecord.parse ts | throwError "unsupported temporalRecordHelper program"
  return Lean.toExpr (ts,p)

elab "temporalRoundSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalRound.lexAll body | throwError "unsupported temporalRound token"
  let some p := TemporalRound.parse ts | throwError "unsupported temporalRound program"
  return Lean.toExpr (ts,p)

elab "temporalRoundHelperSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalRound.lexAll body | throwError "unsupported temporalRoundHelper token"
  let some p := TemporalRound.parse ts | throwError "unsupported temporalRoundHelper program"
  return Lean.toExpr (ts,p)

elab "temporalDeltaSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalDelta.lexAll body | throwError "unsupported temporalDelta token"
  let some p := TemporalDelta.parse ts | throwError "unsupported temporalDelta program"
  return Lean.toExpr (ts,p)
