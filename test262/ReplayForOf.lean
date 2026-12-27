import ReplayBasis
import Test262ForOfTyped
import Test262ForOfSuspend
import Test262ForOfResult
import Test262ForOfClose
import Test262ForOfRead

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "forOfAbrupt%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ForOf.lexAll body | throwError "unsupported loop token"
  let some p := ForOf.abrupt.read ts | throwError "invalid loop syntax"
  return Lean.toExpr (ts,p)

elab "forOfClose%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ForOf.lexAll body | throwError "unsupported loop token"
  let some p := ForOf.Close.profile.read ts | throwError "invalid loop syntax"
  return Lean.toExpr (ts,p)

elab "forOfResult%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ForOf.ResultAccess.lex body | throwError "unsupported result token"
  let some p := ForOf.ResultAccess.read ts | throwError "invalid result test syntax"
  return Lean.toExpr (ts,p)

elab "forOfSuspend%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ForOf.lexAll body | throwError "unsupported loop token"
  let some p := ForOf.Suspend.profile.read ts | throwError "invalid loop syntax"
  return Lean.toExpr (ts,p)

elab "forOfTyped%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ForOf.lexAll body | throwError "unsupported loop token"
  let some p := ForOf.Typed.profile.read ts | throwError "invalid loop syntax"
  return Lean.toExpr (ts,p)
