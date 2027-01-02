import ReplayBasis
import JModelGeneratorFormalFile
import Test262GeneratorFormal

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "generatorFormalSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := GeneratorFormal.lexAll body | throwError "unsupported generatorFormal token"
  let some p := GeneratorFormal.parse ts | throwError "unsupported generatorFormal script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
