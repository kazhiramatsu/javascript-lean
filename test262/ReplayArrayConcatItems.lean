import ReplayBasis
import Test262ArrayConcatItems
import JModelArrayClient
import JModelConcatArguments

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "arrayConcatItemsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ArrayConcatItems.lexAll body | throwError "unsupported arrayConcatItems token"
  let some p := ArrayConcatItems.parse ts | throwError "unsupported arrayConcatItems script"
  return Lean.toExpr (ts,p)

elab "arrayConcatItemsCompareSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ArrayConcatItems.lexAll body | throwError "unsupported arrayConcatItemsCompare token"
  let some p := ArrayConcatItems.parse ts | throwError "unsupported arrayConcatItemsCompare script"
  return Lean.toExpr (ts,p)

elab "arrayConcatItemsSloppySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ArrayConcatItems.lexAll body | throwError "unsupported arrayConcatItemsSloppy token"
  let some p := ArrayConcatItems.parse ts | throwError "unsupported arrayConcatItemsSloppy script"
  return Lean.toExpr (ts,p)
