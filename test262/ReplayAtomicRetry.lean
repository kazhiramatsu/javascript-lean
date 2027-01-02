import ReplayBasis
import JModelAtomicRetryFile
import Test262AtomicRetry

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "atomicRetry%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AtomicRetry.lex body | throwError "unsupported AtomicRetry token"
  let some p := AtomicRetry.parse ts | throwError "invalid AtomicRetry test syntax"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
