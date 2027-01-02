import ReplayBasis
import Test262RegExpUnicodeFlag
import Test262RegExpUnicodeExec
import Test262RegExpUnicodeMatch
import Test262RegExpUnicodeSplit
import Test262RegExpSplitForeign
import Test262RegExpSplitClamp
import Test262RegExpSplitDynamic
import Test262RegExpSplitCapture
import Test262RegExpSplitSpecies
import Test262RegExpSplitEarly
import FlowClassRegExpSplitDynamicFile
import FlowClassRegExpSplitSpeciesFile
import FlowClassRegExpUnicodeMatchFile
import FlowClassRegExpUnicodeExecFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "regExpSplitEarlySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpSplitEarly.lexAll body | throwError "unsupported token"
  let some ss := RegExpSplitEarly.parse ts | throwError "unsupported RegExp borrowed split early exceptions script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpScan.first a,RegExpScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpSplitSpeciesSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpSplitSpecies.lexAll body | throwError "unsupported token"
  let some ss := RegExpSplitSpecies.parse ts | throwError "unsupported RegExp split constructor selection script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpScan.first a,RegExpScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpSplitCaptureSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpSplitCapture.lexAll body | throwError "unsupported token"
  let some ss := RegExpSplitCapture.parse ts | throwError "unsupported RegExp custom split constructor script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpScan.first a,RegExpScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpSplitDynamicSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpSplitDynamic.lexAll body | throwError "unsupported token"
  let some ss := RegExpSplitDynamic.parse ts | throwError "unsupported RegExp custom split state script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpScan.first a,RegExpScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpSplitClampSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpSplitClamp.lexAll body | throwError "unsupported token"
  let some ss := RegExpSplitClamp.parse ts | throwError "unsupported RegExp split with inherited exec script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpScan.first a,RegExpScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpSplitForeignSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpSplitForeign.lexAll body | throwError "unsupported token"
  let some ss := RegExpSplitForeign.parse ts | throwError "unsupported RegExp split foreign constructor script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpScan.first a,RegExpScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpUnicodeSplitSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpUnicodeSplit.lexAll body | throwError "unsupported token"
  let some ss := RegExpUnicodeSplit.parse ts | throwError "unsupported Unicode RegExp split script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpScan.first a,RegExpScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpUnicodeMatchSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpUnicodeMatch.lexAll body | throwError "unsupported token"
  let some ss := RegExpUnicodeMatch.parse ts | throwError "unsupported Unicode RegExp methods script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpScan.first a,RegExpScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpUnicodeExecSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpUnicodeExec.lexAll body | throwError "unsupported token"
  let some ss := RegExpUnicodeExec.parse ts | throwError "unsupported Unicode RegExp exec script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpUnicodeScan.first a,RegExpUnicodeScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpUnicodeFlagSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpUnicodeFlag.lexAll body | throwError "unsupported token"
  let some ss := RegExpUnicodeFlag.parse ts | throwError "unsupported RegExp public Unicode controls script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpScan.first a,RegExpScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)
