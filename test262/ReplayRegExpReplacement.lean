import ReplayBasis
import Test262RegExpParts
import Test262RegExpHint
import Test262RegExpGroups
import Test262RegExpThis
import Test262RegExpArguments
import Test262RegExpCallback
import Test262RegExpSeries
import Test262RegExpResult
import Test262RegExpReplaceState
import Test262RegExpGlobalPrint
import Test262RegExpSubstitution
import FlowClassRegExpSubstitutionFile
import FlowClassRegExpResultFile
import FlowClassRegExpPartsFile
import FlowClassRegExpCallbackFile
import FlowClassRegExpReplaceStateFile
import FlowClassSeriesFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "regExpSubstitutionSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpSubstitution.lexAll body | throwError "unsupported token"
  let some ss := RegExpSubstitution.parse ts | throwError "unsupported RegExp substitutions script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpScan.first a,RegExpScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpGlobalPrintSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpGlobalPrint.lexAll body | throwError "unsupported token"
  let some ss := RegExpGlobalPrint.parse ts | throwError "unsupported RegExp global with a host print binding script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpScan.first a,RegExpScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpReplaceStateSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpReplaceState.lexAll body | throwError "unsupported token"
  let some ss := RegExpReplaceState.parse ts | throwError "unsupported RegExp replacement on mutable receivers script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpScan.first a,RegExpScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpResultSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpResult.lexAll body | throwError "unsupported token"
  let some ss := RegExpResult.parse ts | throwError "unsupported RegExp ordinary result objects script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpScan.first a,RegExpScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpSeriesSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpSeries.lexAll body | throwError "unsupported token"
  let some ss := RegExpSeries.parse ts | throwError "unsupported RegExp exec result series script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpScan.first a,RegExpScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpCallbackSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpCallback.lexAll body | throwError "unsupported token"
  let some ss := RegExpCallback.parse ts | throwError "unsupported RegExp replacement callback script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpScan.first a,RegExpScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpArgumentsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpArguments.lexAll body | throwError "unsupported token"
  let some ss := RegExpArguments.parse ts | throwError "unsupported RegExp callback arguments script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpScan.first a,RegExpScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpThisSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpThis.lexAll body | throwError "unsupported token"
  let some ss := RegExpThis.parse ts | throwError "unsupported RegExp callback this script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpScan.first a,RegExpScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpGroupsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpGroups.lexAll body | throwError "unsupported token"
  let some ss := RegExpGroups.parse ts | throwError "unsupported RegExp raw groups script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpScan.first a,RegExpScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpHintSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpHint.lexAll body | throwError "unsupported token"
  let some ss := RegExpHint.parse ts | throwError "unsupported RegExp conversion hint script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpScan.first a,RegExpScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpPartsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpParts.lexAll body | throwError "unsupported token"
  let some ss := RegExpParts.parse ts | throwError "unsupported RegExp symbolic split script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpScan.first a,RegExpScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)
