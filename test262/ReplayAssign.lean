import ReplayBasis
import Test262ClassOverride
import Test262ClassSuper
import Test262ClassDefault
import Test262SuperPoison
import Test262SuperKey
import Test262SuperCalls
import Test262SuperErrors
import Test262SuperMethod
import Test262SuperUnbound
import Test262DeleteFinal
import Test262DeleteScript
import Test262DeleteArgs
import Test262DeleteOrdinary
import Test262Delete
import Test262DeleteRedirect
import Test262AssignmentPattern
import Test262AssignmentOrder
import Test262AssignmentClose
import Test262AssignmentDescriptor
import Test262AssignmentDeleted
import Test262AssignmentReadonly
import Test262AssignmentGlobal
import Test262AssignmentVariable
import Test262AssignmentEnv
import Test262AssignmentEnvCounter
import Test262CompoundEnvCounter
import Test262UpdateEnvRedirect
import Test262AssignmentProperty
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

elab "assignmentPropertySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AssignmentProperty.lexAll body | throwError "unsupported assignmentProperty token"
  let some p := AssignmentProperty.parse ts | throwError "unsupported assignmentProperty script"
  return Lean.toExpr (ts,p)

elab "assignmentEnvSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AssignmentEnv.lexAll body | throwError "unsupported assignmentEnv token"
  let some p := AssignmentEnv.parse ts | throwError "unsupported assignmentEnv script"
  return Lean.toExpr (ts,p)

elab "assignmentVariableSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AssignmentVariable.lexAll body | throwError "unsupported assignmentVariable token"
  let some p := AssignmentVariable.parse ts | throwError "unsupported assignmentVariable script"
  return Lean.toExpr (ts,p)

elab "assignmentGlobalSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AssignmentGlobal.lexAll body | throwError "unsupported assignmentGlobal token"
  let some p := AssignmentGlobal.parse ts | throwError "unsupported assignmentGlobal script"
  return Lean.toExpr (ts,p)

elab "assignmentReadonlySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AssignmentReadonly.lexAll body | throwError "unsupported assignmentReadonly token"
  let some p := AssignmentReadonly.parse ts | throwError "unsupported assignmentReadonly script"
  return Lean.toExpr (ts,p)

elab "assignmentSilentSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AssignmentReadonly.lexAll body | throwError "unsupported assignmentSilent token"
  let some p := AssignmentReadonly.parse ts | throwError "unsupported assignmentSilent script"
  return Lean.toExpr (ts,p)

elab "assignmentDeletedSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AssignmentDeleted.lexAll body | throwError "unsupported assignmentDeleted token"
  let some p := AssignmentDeleted.parse ts | throwError "unsupported assignmentDeleted script"
  return Lean.toExpr (ts,p)

elab "assignmentDescriptorSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AssignmentDescriptor.lexAll body | throwError "unsupported assignmentDescriptor token"
  let some p := AssignmentDescriptor.parse ts | throwError "unsupported assignmentDescriptor script"
  return Lean.toExpr (ts,p)

elab "assignmentCloseSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AssignmentClose.lexAll body | throwError "unsupported assignmentClose token"
  let some p := AssignmentClose.parse ts | throwError "unsupported assignmentClose script"
  return Lean.toExpr (ts,p)

elab "assignmentOrderSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AssignmentOrder.lexAll body | throwError "unsupported assignmentOrder token"
  let some p := AssignmentOrder.parse ts | throwError "unsupported assignmentOrder script"
  return Lean.toExpr (ts,p)

elab "assignmentOrderWithSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AssignmentOrder.lexAll body | throwError "unsupported assignmentOrderWith token"
  let some p := AssignmentOrder.parse ts | throwError "unsupported assignmentOrderWith script"
  return Lean.toExpr (ts,p)

elab "assignmentPatternSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AssignmentPattern.lexAll body | throwError "unsupported assignmentPattern token"
  let some p := AssignmentPattern.parse ts | throwError "unsupported assignmentPattern script"
  return Lean.toExpr (ts,p)

elab "deleteReferenceSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := Delete.lexAll body | throwError "unsupported deleteReference token"
  let some p := Delete.parse ts | throwError "unsupported deleteReference script"
  return Lean.toExpr (ts,p)

elab "deleteOrdinarySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := DeleteOrdinary.lexAll body | throwError "unsupported deleteOrdinary token"
  let some p := DeleteOrdinary.parse ts | throwError "unsupported deleteOrdinary script"
  return Lean.toExpr (ts,p)

elab "deleteOrdinarySloppySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := DeleteOrdinary.lexAll body | throwError "unsupported deleteOrdinarySloppy token"
  let some p := DeleteOrdinary.parse ts | throwError "unsupported deleteOrdinarySloppy script"
  return Lean.toExpr (ts,p)

elab "deleteOrdinaryStrictSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := DeleteOrdinary.lexAll body | throwError "unsupported deleteOrdinaryStrict token"
  let some p := DeleteOrdinary.parse ts | throwError "unsupported deleteOrdinaryStrict script"
  return Lean.toExpr (ts,p)

elab "deleteArgsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := DeleteArgs.lexAll body | throwError "unsupported deleteArgs token"
  let some p := DeleteArgs.parse ts | throwError "unsupported deleteArgs script"
  return Lean.toExpr (ts,p)

elab "deleteArgsSloppySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := DeleteArgs.lexAll body | throwError "unsupported deleteArgsSloppy token"
  let some p := DeleteArgs.parse ts | throwError "unsupported deleteArgsSloppy script"
  return Lean.toExpr (ts,p)

elab "deleteScriptSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := DeleteScript.lexAll body | throwError "unsupported deleteScript token"
  let some p := DeleteScript.parse ts | throwError "unsupported deleteScript script"
  return Lean.toExpr (ts,p)

elab "deleteScriptSloppySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := DeleteScript.lexAll body | throwError "unsupported deleteScriptSloppy token"
  let some p := DeleteScript.parse ts | throwError "unsupported deleteScriptSloppy script"
  return Lean.toExpr (ts,p)

elab "deleteFinalSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := DeleteFinal.lexAll body | throwError "unsupported deleteFinal token"
  let some p := DeleteFinal.parse ts | throwError "unsupported deleteFinal script"
  return Lean.toExpr (ts,p)

elab "deleteFinalStrictSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := DeleteFinal.lexAll body | throwError "unsupported deleteFinalStrict token"
  let some p := DeleteFinal.parse ts | throwError "unsupported deleteFinalStrict script"
  return Lean.toExpr (ts,p)

elab "superUnboundSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := SuperUnbound.lexAll body | throwError "unsupported superUnbound token"
  let some p := SuperUnbound.parse ts | throwError "unsupported superUnbound script"
  return Lean.toExpr (ts,p)

elab "superMethodSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := SuperMethod.lexAll body | throwError "unsupported superMethod token"
  let some p := SuperMethod.parse ts | throwError "unsupported superMethod script"
  return Lean.toExpr (ts,p)

elab "superErrorsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := SuperErrors.lexAll body | throwError "unsupported superErrors token"
  let some p := SuperErrors.parse ts | throwError "unsupported superErrors script"
  return Lean.toExpr (ts,p)

elab "superErrorsSloppySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := SuperErrors.lexAll body | throwError "unsupported superErrorsSloppy token"
  let some p := SuperErrors.parse ts | throwError "unsupported superErrorsSloppy script"
  return Lean.toExpr (ts,p)

elab "superErrorsStrictSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := SuperErrors.lexAll body | throwError "unsupported superErrorsStrict token"
  let some p := SuperErrors.parse ts | throwError "unsupported superErrorsStrict script"
  return Lean.toExpr (ts,p)

elab "superCallsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := SuperCalls.lexAll body | throwError "unsupported superCalls token"
  let some p := SuperCalls.parse ts | throwError "unsupported superCalls script"
  return Lean.toExpr (ts,p)

elab "superKeySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := SuperKey.lexAll body | throwError "unsupported superKey token"
  let some p := SuperKey.parse ts | throwError "unsupported superKey script"
  return Lean.toExpr (ts,p)

elab "superPoisonSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := SuperPoison.lexAll body | throwError "unsupported superPoison token"
  let some p := SuperPoison.parse ts | throwError "unsupported superPoison script"
  return Lean.toExpr (ts,p)

elab "classDefaultSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ClassDefault.lexAll body | throwError "unsupported classDefault token"
  let some p := ClassDefault.parse ts | throwError "unsupported classDefault script"
  return Lean.toExpr (ts,p)

elab "classSuperSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ClassSuper.lexAll body | throwError "unsupported classSuper token"
  let some p := ClassSuper.parse ts | throwError "unsupported classSuper script"
  return Lean.toExpr (ts,p)

elab "classOverrideSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ClassOverride.lexAll body | throwError "unsupported classOverride token"
  let some p := ClassOverride.parse ts | throwError "unsupported classOverride script"
  return Lean.toExpr (ts,p)
