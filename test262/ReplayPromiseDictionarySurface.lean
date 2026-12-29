import ReplayBasis
import Test262PromiseDictionarySurface

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "promiseDictionarySurfaceSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := PromiseDictionarySurface.lexAll body | throwError "unsupported promiseDictionarySurface token"
  let some p := PromiseDictionarySurface.parse ts | throwError "unsupported promiseDictionarySurface script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
