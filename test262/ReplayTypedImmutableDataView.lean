import ReplayBasis
import JModelImmutableDataViewFile
import Test262TypedImmutableDataView

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "typedImmutableDataView%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TypedImmutableDataView.lex body | throwError "unsupported TypedImmutableDataView token"
  let some p := TypedImmutableDataView.parse ts | throwError "invalid TypedImmutableDataView test syntax"
  return Lean.toExpr (ts,p)
