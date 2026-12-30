import ReplayBasis
import Test262FunctionEarlyEval

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
open JsProof.Test262

elab "functionEarlyEvalSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := FunctionEarlyEval.lex body | throwError "unsupported early SyntaxError in literal direct eval script tokens"
  let some invocation := FunctionEarlyEval.parse tokens | throwError "unsupported early SyntaxError in literal direct eval script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
