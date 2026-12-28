import ReplayBasis
import Test262FunctionAccess

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "functionAccessSloppy%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := FunctionAccess.lex body | throwError "unsupported function property token"
  let some p := FunctionAccess.read .sloppy ts | throwError "invalid function property test syntax"
  return Lean.toExpr (ts,p)


elab "functionAccess%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := FunctionAccess.lex body | throwError "unsupported function property token"
  let some p := FunctionAccess.read .both ts | throwError "invalid function property test syntax"
  return Lean.toExpr (ts,p)

elab "functionAccessStrict%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := FunctionAccess.lex body | throwError "unsupported function property token"
  let some p := FunctionAccess.read .strict ts | throwError "invalid function property test syntax"
  return Lean.toExpr (ts,p)
