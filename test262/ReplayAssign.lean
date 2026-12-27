import ReplayBasis
import Test262MemberIdentifier
import Test262UpdateCoerce
import Test262UpdateAccess
import Test262UpdateEnv
import Test262Update
import Test262CompoundName
import Test262CompoundPrivate
import Test262CompoundWrite
import Test262CompoundMissing
import Test262CompoundEnv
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

elab "compoundEnvSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := CompoundEnv.lexAll body | throwError "unsupported compoundEnv token"
  let some p := CompoundEnv.parse ts | throwError "unsupported compoundEnv script"
  return Lean.toExpr (ts,p)

elab "compoundMissingSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := CompoundMissing.lexAll body | throwError "unsupported compoundMissing token"
  let some p := CompoundMissing.parse ts | throwError "unsupported compoundMissing script"
  return Lean.toExpr (ts,p)

elab "compoundWriteSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := CompoundWrite.lexAll body | throwError "unsupported compoundWrite token"
  let some p := CompoundWrite.parse ts | throwError "unsupported compoundWrite script"
  return Lean.toExpr (ts,p)

elab "compoundPrivateSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := CompoundPrivate.lexAll body | throwError "unsupported compoundPrivate token"
  let some p := CompoundPrivate.parse ts | throwError "unsupported compoundPrivate script"
  return Lean.toExpr (ts,p)

elab "compoundNameSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := CompoundName.lexAll body | throwError "unsupported compoundName token"
  let some p := CompoundName.parse ts | throwError "unsupported compoundName script"
  return Lean.toExpr (ts,p)

elab "updateSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := Update.lexAll body | throwError "unsupported update token"
  let some p := Update.parse ts | throwError "unsupported update script"
  return Lean.toExpr (ts,p)

elab "updateEnvSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := UpdateEnv.lexAll body | throwError "unsupported updateEnv token"
  let some p := UpdateEnv.parse ts | throwError "unsupported updateEnv script"
  return Lean.toExpr (ts,p)

elab "updateAccessSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := UpdateAccess.lexAll body | throwError "unsupported updateAccess token"
  let some p := UpdateAccess.parse ts | throwError "unsupported updateAccess script"
  return Lean.toExpr (ts,p)

elab "updateCoerceSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := UpdateCoerce.lexAll body | throwError "unsupported updateCoerce token"
  let some p := UpdateCoerce.parse ts | throwError "unsupported updateCoerce script"
  return Lean.toExpr (ts,p)

elab "memberIdentifierSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := MemberIdentifier.lexAll body | throwError "unsupported memberIdentifier token"
  let some p := MemberIdentifier.parse ts | throwError "unsupported memberIdentifier script"
  return Lean.toExpr (ts,p)
