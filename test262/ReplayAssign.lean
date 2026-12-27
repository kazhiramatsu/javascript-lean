import ReplayBasis
import Test262CompoundAccess
import Test262Compound
import Test262Assign
import Test262AssignProxy
import Test262AssignArray

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "assignSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := Assignments.lexAll body | throwError "unsupported token"
  let some ss := Assignments.parse ts | throwError "unsupported assignment program"
  return Lean.toExpr (ts, ss)

elab "assignArraySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let some stripped := Assignments.stripComments body | throwError "invalid comment"
  let some rewritten := Arrow.prepare stripped | throwError "invalid arrow"
  let .ok ts := ArrayAssignments.lexAll body | throwError "unsupported token"
  let some ss := ArrayAssignments.parse ts | throwError "unsupported assignment program"
  return Lean.toExpr (stripped, rewritten, ts, ss)

elab "assignProxySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ProxyAssignments.lexAll body | throwError "unsupported token"
  let some ss := ProxyAssignments.parse ts | throwError "unsupported assignment program"
  return Lean.toExpr (ts, ss)

elab "compoundSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := Compound.lexAll body | throwError "unsupported compound token"
  let some p := Compound.parse ts | throwError "unsupported compound script"
  return Lean.toExpr (ts,p)

elab "compoundAccessSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := CompoundAccess.lexAll body | throwError "unsupported compoundAccess token"
  let some p := CompoundAccess.parse ts | throwError "unsupported compoundAccess script"
  return Lean.toExpr (ts,p)
