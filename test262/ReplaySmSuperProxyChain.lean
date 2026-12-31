import ReplayBasis
import Test262SmSuperProxyChain

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "smSuperProxyChain%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := SmSuperProxyChain.lex body | throwError "unsupported SmSuperProxyChain token"
  let some p := SmSuperProxyChain.parse ts | throwError "invalid SmSuperProxyChain test syntax"
  return Lean.toExpr (ts,p)
