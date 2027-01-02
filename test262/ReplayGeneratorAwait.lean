import ReplayBasis
import JModelGeneratorAwaitFile
import Test262GeneratorAwait

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "generatorAwaitSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := GeneratorAwait.lexAll body | throwError "unsupported generatorAwait token"
  let some p := GeneratorAwait.parse ts | throwError "unsupported generatorAwait script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
