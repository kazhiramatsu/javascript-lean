import ReplayBasis
import Test262AsyncAtomicRace

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "asyncAtomicRace%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncAtomicRace.lex body | throwError "unsupported AsyncAtomicRace token"
  let some p := AsyncAtomicRace.parse ts | throwError "invalid AsyncAtomicRace test syntax"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
