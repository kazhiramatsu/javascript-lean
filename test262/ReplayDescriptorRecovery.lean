import ReplayBasis
import JModelDescriptorFile
import Test262SearchTrace
import Test262DescriptorRecovery

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "descriptorRecoverySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let some trace := proposeSearch body DescriptorRecovery.parse | throwError "unsupported descriptor recovery script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr trace)
