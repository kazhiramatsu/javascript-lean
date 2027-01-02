import ReplayBasis
import Test262ThrowType
import Test262ArraySearchPower
import Test262SearchEffects
import Test262SearchTrace
import Test262SortSplit
import Test262Arguments
import ObjectContract
import Test262ArgumentSequence
import Test262EvalErrors
import Test262ArgumentEscape
import Test262LegacyCaller
import Test262ArgumentContext
import Test262ArgumentProbe
import Test262Unmapped
import FlowClassSlotFile
import FlowClassProbeAccess
import FlowClassSlotContext
import FlowClassEscapeFile
import FlowClassSearchFile
import FlowClassSearchEffectsFile
import FlowClassSortFile
import FlowEvalErrorsFile
import FlowLegacyCallerFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "searchSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let some trace := proposeSearch body SearchScripts.Power.parse | throwError "unsupported array search"
  return Lean.toExpr trace

elab "searchEffectsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok source := SearchEffects.prepare body | throwError "invalid update or comment"
  let some trace := proposeSearch source SearchEffects.parse | throwError "unsupported search effects"
  return Lean.toExpr trace

elab "sortSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := SortScripts.lexAll body | throwError "unsupported token"
  let some ss := SortScripts.parse ts | throwError "unsupported array sort program"
  let (a,b) := ArrayScan.chunks body
  let some mid := SortScripts.execute SortScripts.start (SortScripts.before ss)
    | throwError "unsupported array sort prefix"
  return Lean.toExpr (a,b,ArrayBlocks.first a,ArrayBlocks.second a b,ts,ss,mid,a.utf8ByteSize,b.utf8ByteSize)

elab "argumentsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let some trace := proposeSearch body (fun ts => (ArgumentScripts.parseProgram ts).map List.singleton)
    | throwError "unsupported arguments object script"
  return Lean.toExpr trace

elab "evalErrorsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let some trace := proposeSearch body (fun ts => (EvalErrors.parseProgram ts).map List.singleton)
    | throwError "unsupported evalErrors script"
  return Lean.toExpr trace

elab "argumentEscapeSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ArgumentEscape.lexAll body | throwError "unsupported token"
  let some ss := ArgumentEscape.parse ts | throwError "unsupported escaped arguments program"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,FrameScan.first a,FrameScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "legacyCallerSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let some trace := proposeSearch body (fun ts => (LegacyCaller.parseProgram ts).map List.singleton)
    | throwError "unsupported legacyCaller script"
  return Lean.toExpr trace

elab "argumentContextsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let some trace := proposeSearch body (fun ts => (ArgumentContexts.parseProgram ts).map List.singleton)
    | throwError "unsupported argumentContexts script"
  return Lean.toExpr trace

elab "argumentProbesSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let some trace := proposeSearch body (fun ts => (ArgumentProbes.parseProgram ts).map List.singleton)
    | throwError "unsupported argumentProbes script"
  return Lean.toExpr trace

elab "unmappedSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let some trace := proposeSearch body (fun ts => (UnmappedScripts.parseProgram ts).map List.singleton)
    | throwError "unsupported unmapped arguments object script"
  return Lean.toExpr trace

elab "throwTypeSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ThrowType.lexAll body | throwError "unsupported throwType token"
  let some p := ThrowType.parse ts | throwError "unsupported throwType script"
  return Lean.toExpr (ts,p)
