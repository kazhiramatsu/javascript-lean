import ReplayBasis
import FlowCallbackVariants
import Test262Callback
import Test262CallbackBranch
import Test262Frame
import FlowFrameFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "callbackSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := CallbackScripts.lexAll body | throwError "unsupported token"
  let some ss := CallbackScripts.parse ts | throwError "unsupported array callback program"
  return Lean.toExpr (ts, ss)

elab "branchSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := BranchScripts.lexAll body | throwError "unsupported token"
  let some ss := BranchScripts.parse ts | throwError "unsupported conditional array callback program"
  return Lean.toExpr (ts, ss)

elab "frameSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := FrameScripts.lexAll body | throwError "unsupported token"
  let some ss := FrameScripts.parse ts | throwError "unsupported array callback frame program"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,FrameScan.first a,FrameScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)
