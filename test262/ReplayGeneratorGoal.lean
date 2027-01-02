import ReplayBasis
import JModelGeneratorGoalFile
import Test262GeneratorGoal

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "generatorGoalSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := GeneratorGoal.lexAll body | throwError "unsupported generatorGoal token"
  let some p := GeneratorGoal.parse ts | throwError "unsupported generatorGoal script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
