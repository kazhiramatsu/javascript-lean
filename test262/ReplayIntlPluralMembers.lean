import ReplayBasis
import Test262IntlPluralMembers

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "intlPluralMembersSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IntlPluralMembers.lexAll body | throwError "unsupported intlPluralMembers token"
  let some p := IntlPluralMembers.parse ts | throwError "unsupported intlPluralMembers script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
