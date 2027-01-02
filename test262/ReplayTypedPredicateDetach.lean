import ReplayBasis
import JModelTypedPredicateJournal
import Test262TypedPredicateDetach

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "typedPredicateDetachSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TypedPredicateDetach.lexAll body | throwError "unsupported typedPredicateDetach token"
  let some p := TypedPredicateDetach.parse ts | throwError "unsupported typedPredicateDetach script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
