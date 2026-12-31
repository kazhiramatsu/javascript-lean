import Test262TemporalTableYear
import Test262TemporalYear
import Test262TemporalDay
import Test262TemporalEnd
import Test262TemporalSeriesFragments
import Test262TemporalBoundaryFragments
import Test262TemporalMoveStaged
import Test262TemporalOrdinal
import Test262TemporalRows
import Test262TemporalInterval
import Test262TemporalMonthLoopCertificate
import Test262TemporalDistance
import Test262TemporalPair
import Test262TemporalMatrix
import Test262TemporalWrap
import Test262TemporalChain
import Test262TemporalFuture
import Test262TemporalRejectLoop
import Test262TemporalDurationReject
import Test262TemporalDurationInfinity
import Test262TemporalDurationLimit
import Test262TemporalDurationString
import Test262TemporalDurationOperand
import Test262TemporalFraction
import Test262TemporalAlias
import Test262TemporalFault
import Test262TemporalMerge
import Lean.Data.Json

set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
open JsProof.Test262 JsProof.Values

private def choose (kind header body : String) : Option String :=
  match kind.splitOn "/" with
  | ["temporalDay"] => do
    guard (headerOK header)
    let .ok ts := TemporalDay.lexAll body | none
    let p ← TemporalDay.parse ts
    guard (TemporalDay.check p)
    return kind
  | ["temporalEnd"] => do
    guard (headerOK header)
    let .ok ts := TemporalEnd.lexAll body | none
    let p ← TemporalEnd.parse ts
    guard (TemporalEnd.check p)
    return kind
  | ["temporalSeries"] => do
    guard (headerOK header)
    let (_,p) ← TemporalSeries.Fragments.propose body
    guard (TemporalSeries.check p)
    return kind
  | ["temporalOrdinal"] => do
    guard (headerOK header)
    let .ok ts := TemporalOrdinal.lexAll body | none
    let p ← TemporalOrdinal.parse ts
    guard (TemporalOrdinal.verify p)
    return kind
  | ["temporalInterval"] => do
    guard (headerOK header)
    guard (TemporalInterval.candidate body)
    return kind
  | ["temporalMonthLoop"] => do
    guard (headerOK header)
    let .ok ts := TemporalMonthLoop.lexAll body | none
    let p ← TemporalMonthLoop.parse ts
    guard (TemporalMonthLoop.check p)
    return kind
  | ["temporalDistance"] => do
    guard (headerOK header)
    guard (TemporalDistance.candidate body)
    return kind
  | ["temporalWrap"] => do
    guard (headerOK header)
    guard (TemporalWrap.candidate body)
    return kind
  | ["temporalPairDate"]
  | ["temporalPairTime"]
  | ["temporalPairMonth"]
  | ["temporalPairZoned"] => do
    guard (headerOK header)
    guard (TemporalPair.candidate body)
    return kind
  | ["temporalMatrixDate"]
  | ["temporalMatrixTime"]
  | ["temporalMatrixZoned"]
  | ["temporalMatrixMonth"] => do
    guard (headerOK header)
    guard (TemporalMatrix.candidate body)
    return kind
  | ["temporalRows"] => do
    guard (headerOK header)
    guard (TemporalRows.candidate body)
    return kind
  | ["temporalYearTable"] => do
    guard (headerOK header)
    let .ok ts := TemporalTable.Years.lexAll body | none
    let p ← TemporalTable.Years.parse ts
    guard p.check
    return kind
  | ["temporalSpan"] => do
    guard (headerOK header)
    let .ok ts := TemporalMonth.lexAll body | none
    let p ← TemporalTable.Months.parse ts
    guard (TemporalTable.Months.check p)
    return kind
  | ["temporalCycle"] => do
    guard (headerOK header)
    let .ok ts := TemporalYear.lexAll body | none
    let p ← TemporalYear.parse ts
    guard (TemporalYear.check p)
    return kind
  | ["temporalFrom"]
  | ["temporalMoveISO"]
  | ["temporalMoveDate"]
  | ["temporalMoveTime"]
  | ["temporalMoveZoned"]
  | ["temporalMoveMonth"] => do
    guard (headerOK header)
    let ctx ← TemporalMove.context body true
    let parts ← TemporalMove.chunks ctx body
    guard (TemporalMove.verify ctx (parts.toList.map Prod.snd))
    return kind
  | ["temporalBoundary"] => do
    guard (headerOK header)
    let parts ← TemporalBoundary.Fragments.chunks body
    let p ← TemporalBoundary.Fragments.assemble (parts.toList.map Prod.snd)
    guard (TemporalBoundary.ready p)
    return kind
  | ["temporalChain"] => do
    guard (headerOK header)
    let .ok ts := TemporalChain.lexAll body | none
    let p ← TemporalChain.parse ts
    guard (TemporalChain.ready p)
    return kind
  | ["temporalFuture"] => do
    guard (headerOK header)
    let .ok ts := TemporalFuture.lexAll body | none
    let p ← TemporalFuture.parse ts
    guard (TemporalFuture.check p)
    return kind
  | ["temporalRejectLoop"] => do
    guard (headerOK header)
    let .ok ts := TemporalRejectLoop.lexAll body | none
    let p ← TemporalRejectLoop.parse ts
    guard (TemporalRejectLoop.accepted p)
    return kind
  | ["temporalDurationReject"] => do
    guard (headerOK header)
    let .ok ts := TemporalDurationReject.lexAll body | none
    let p ← TemporalDurationReject.parse ts
    guard (TemporalDurationReject.check p)
    return kind
  | ["temporalDurationInfinity"] => do
    guard (headerOK header)
    let .ok ts := TemporalDurationInfinity.lexAll body | none
    let p ← TemporalDurationInfinity.parse ts
    guard (TemporalDurationInfinity.check p)
    return kind
  | ["temporalDurationLimit"] => do
    guard (headerOK header)
    let pieces ← TemporalDurationLimit.chunks body
    let p ← TemporalDurationLimit.assemble (pieces.toList.map Prod.snd)
    guard (TemporalDurationLimit.check p)
    return kind
  | ["temporalDurationStringHelper"] => do
    guard (headerOK header)
    let .ok ts := TemporalDurationString.lexAll body | none
    let p ← TemporalDurationString.parse ts
    guard (TemporalDurationString.check true p)
    return kind
  | ["temporalDurationString"] => do
    guard (headerOK header)
    let .ok ts := TemporalDurationString.lexAll body | none
    let p ← TemporalDurationString.parse ts
    guard (TemporalDurationString.check false p)
    return kind
  | ["temporalDurationOperandHelper"] => do
    guard (headerOK header)
    let .ok ts := TemporalDurationOperand.lexAll body | none
    let p ← TemporalDurationOperand.parse ts
    guard (TemporalDurationOperand.check true p)
    return kind
  | ["temporalDurationOperand"] => do
    guard (headerOK header)
    let .ok ts := TemporalDurationOperand.lexAll body | none
    let p ← TemporalDurationOperand.parse ts
    guard (TemporalDurationOperand.check false p)
    return kind
  | ["temporalFraction"] => do
    guard (headerOK header)
    let .ok ts := TemporalFraction.lexAll body | none
    let p ← TemporalFraction.parse ts
    guard (TemporalFraction.check p)
    return kind
  | ["temporalAlias"] => do
    guard (headerOK header)
    let .ok ts := TemporalAlias.lexAll body | none
    let p ← TemporalAlias.parse ts
    guard (TemporalAlias.check p)
    return kind
  | ["temporalFault"] => do
    guard (headerOK header)
    let .ok ts := TemporalFault.lexAll body | none
    let p ← TemporalFault.parse ts
    guard (TemporalFault.check p)
    return kind
  | ["temporalMerge"] => do
    guard (headerOK header)
    let .ok ts := TemporalMerge.lexAll body | none
    let p ← TemporalMerge.parse ts
    guard (TemporalMerge.check p)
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
