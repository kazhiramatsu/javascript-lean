import ReplayBasis
import Test262SearchTrace
import Test262EnumerateOwn

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "enumerateOwnSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let some source := QuotedSearch.ascii body | throwError "unsupported source outside literals"
  let some trace := proposeSearch source EnumerateOwn.parse | throwError "unsupported EnumerateOwn script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr trace)
