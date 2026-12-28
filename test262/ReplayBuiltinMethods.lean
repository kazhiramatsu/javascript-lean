import ReplayBasis
import Test262ArrayOf
import Test262MethodBuiltin

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "methodBuiltinSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := MethodBuiltin.lexAll body | throwError "unsupported methodBuiltin token"
  let some p := MethodBuiltin.parse ts | throwError "unsupported methodBuiltin script"
  return Lean.toExpr (ts,p)

elab "methodBuiltin26Snapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := MethodBuiltin.lexAll body | throwError "unsupported methodBuiltin26 token"
  let some p := MethodBuiltin.parse ts | throwError "unsupported methodBuiltin26 script"
  return Lean.toExpr (ts,p)

elab "arrayOfSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ArrayOf.lexAll body | throwError "unsupported arrayOf token"
  let some p := ArrayOf.parse ts | throwError "unsupported arrayOf script"
  return Lean.toExpr (ts,p)

elab "arrayOfHelperSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ArrayOf.lexAll body | throwError "unsupported arrayOfHelper token"
  let some p := ArrayOf.parse ts | throwError "unsupported arrayOfHelper script"
  return Lean.toExpr (ts,p)
