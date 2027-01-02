import ReplayBasis
import FlowLinear
import JModelAsyncBare
import Test262AsyncClassBare
import Test262AsyncClassAll
import Test262AsyncElements
import Test262AsyncPatternThrow
import FlowAsyncPatternThrowFile
import FlowAsyncElementsFile
import FlowAsyncClassAllFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "asyncClassBareSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncClassAll.lexAll body | throwError "unsupported async token"
  let some p := AsyncClassBare.parse ts | throwError "unsupported private async class client"
  return Lean.toExpr (ts, p)

elab "asyncClassAllSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncClassAll.lexAll body | throwError "unsupported async token"
  let some p := AsyncClassAll.parse ts | throwError "unsupported async class aggregate"
  return Lean.toExpr (ts, p)

elab "asyncElementsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncElements.lexAll body | throwError "unsupported async token"
  let some p := AsyncElements.read ts | throwError "unsupported async class observer"
  return Lean.toExpr (ts, p)

elab "asyncPatternThrowSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncPatternThrow.lexAll body | throwError "unsupported async token"
  let some p := AsyncPatternThrow.parse ts | throwError "unsupported synchronous assertion"
  return Lean.toExpr (ts, p)
