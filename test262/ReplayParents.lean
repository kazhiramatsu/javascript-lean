import ReplayBasis
import Test262KeyedEach
import Test262KeyedIterator
import Test262KeyedTable
import Test262ClassBoxed
import Test262ClassArray
import Test262ClassDynamic
import Test262ClassAccessorKeys
import Test262ClassDescriptor
import Test262ClassFieldTrap
import Test262ClassPrivateClosed
import Test262ClassFieldKeys
import Test262ClassSpecial
import Test262ClassFieldValue
import Test262ClassPrivateShared
import Test262ClassPrivateFields
import Test262ClassPrivateMembers
import Test262ClassPrivateBase
import Test262ClassPrivateOrder
import Test262ClassAsi
import Test262ClassShape
import Test262ClassSchedule
import Test262ClassStatic
import Test262ClassExtends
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

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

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

elab "classExtendsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ClassExtends.lexAll body | throwError "unsupported classExtends token"
  let some p := ClassExtends.parse ts | throwError "unsupported classExtends script"
  return Lean.toExpr (ts,p)

elab "classStaticSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ClassStatic.lexAll body | throwError "unsupported classStatic token"
  let some p := ClassStatic.parse ts | throwError "unsupported classStatic script"
  return Lean.toExpr (ts,p)

elab "classStaticOrderSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ClassStatic.lexAll body | throwError "unsupported classStaticOrder token"
  let some p := ClassStatic.parse ts | throwError "unsupported classStaticOrder script"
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

elab "classScheduleSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ClassSchedule.lexAll body | throwError "unsupported classSchedule token"
  let some p := ClassSchedule.parse ts | throwError "unsupported classSchedule script"
  return Lean.toExpr (ts,p)

elab "classSchedulePropertiesSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ClassSchedule.lexAll body | throwError "unsupported classScheduleProperties token"
  let some p := ClassSchedule.parse ts | throwError "unsupported classScheduleProperties script"
  return Lean.toExpr (ts,p)

elab "classShapeSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ClassShape.lexAll body | throwError "unsupported classShape token"
  let some p := ClassShape.parse ts | throwError "unsupported classShape script"
  return Lean.toExpr (ts,p)

elab "classAsiSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ClassAsi.lexAll body | throwError "unsupported classAsi token"
  let some p := ClassAsi.parse ts | throwError "unsupported classAsi script"
  return Lean.toExpr (ts,p)

elab "classPrivateOrderSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ClassPrivateOrder.lexAll body | throwError "unsupported classPrivateOrder token"
  let some p := ClassPrivateOrder.parse ts | throwError "unsupported classPrivateOrder script"
  return Lean.toExpr (ts,p)

elab "classPrivateBaseSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ClassPrivateBase.lexAll body | throwError "unsupported classPrivateBase token"
  let some p := ClassPrivateBase.parse ts | throwError "unsupported classPrivateBase script"
  return Lean.toExpr (ts,p)

elab "classPrivateMembersSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ClassPrivateMembers.lexAll body | throwError "unsupported classPrivateMembers token"
  let some p := ClassPrivateMembers.parse ts | throwError "unsupported classPrivateMembers script"
  return Lean.toExpr (ts,p)

elab "classPrivateFieldsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ClassPrivateFields.lexAll body | throwError "unsupported classPrivateFields token"
  let some p := ClassPrivateFields.parse ts | throwError "unsupported classPrivateFields script"
  return Lean.toExpr (ts,p)

elab "classPrivateSharedSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ClassPrivateShared.lexAll body | throwError "unsupported classPrivateShared token"
  let some p := ClassPrivateShared.parse ts | throwError "unsupported classPrivateShared script"
  return Lean.toExpr (ts,p)

elab "classFieldValueSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ClassFieldValue.lexAll body | throwError "unsupported classFieldValue token"
  let some p := ClassFieldValue.parse ts | throwError "unsupported classFieldValue script"
  return Lean.toExpr (ts,p)

elab "classSpecialSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ClassSpecial.lexAll body | throwError "unsupported classSpecial token"
  let some p := ClassSpecial.parse ts | throwError "unsupported classSpecial script"
  return Lean.toExpr (ts,p)

elab "classSpecialPropertiesSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ClassSpecial.lexAll body | throwError "unsupported classSpecialProperties token"
  let some p := ClassSpecial.parse ts | throwError "unsupported classSpecialProperties script"
  return Lean.toExpr (ts,p)

elab "classFieldKeysSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ClassFieldKeys.lexAll body | throwError "unsupported classFieldKeys token"
  let some p := ClassFieldKeys.parse ts | throwError "unsupported classFieldKeys script"
  return Lean.toExpr (ts,p)

elab "classFieldKeysLogSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ClassFieldKeys.lexAll body | throwError "unsupported classFieldKeysLog token"
  let some p := ClassFieldKeys.parse ts | throwError "unsupported classFieldKeysLog script"
  return Lean.toExpr (ts,p)

elab "classPrivateClosedStrictSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ClassPrivateClosed.lexAll body | throwError "unsupported classPrivateClosedStrict token"
  let some p := ClassPrivateClosed.parse ts | throwError "unsupported classPrivateClosedStrict script"
  return Lean.toExpr (ts,p)

elab "classFieldTrapSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ClassFieldTrap.lexAll body | throwError "unsupported classFieldTrap token"
  let some p := ClassFieldTrap.parse ts | throwError "unsupported classFieldTrap script"
  return Lean.toExpr (ts,p)

elab "classFieldTrapLogSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ClassFieldTrap.lexAll body | throwError "unsupported classFieldTrapLog token"
  let some p := ClassFieldTrap.parse ts | throwError "unsupported classFieldTrapLog script"
  return Lean.toExpr (ts,p)

elab "classFieldTrapStrictSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ClassFieldTrap.lexAll body | throwError "unsupported classFieldTrapStrict token"
  let some p := ClassFieldTrap.parse ts | throwError "unsupported classFieldTrapStrict script"
  return Lean.toExpr (ts,p)

elab "classDescriptorSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ClassDescriptor.lexAll body | throwError "unsupported classDescriptor token"
  let some p := ClassDescriptor.parse ts | throwError "unsupported classDescriptor script"
  return Lean.toExpr (ts,p)

elab "classDescriptorPropertiesSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ClassDescriptor.lexAll body | throwError "unsupported classDescriptorProperties token"
  let some p := ClassDescriptor.parse ts | throwError "unsupported classDescriptorProperties script"
  return Lean.toExpr (ts,p)

elab "classAccessorKeysSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ClassAccessorKeys.lexAll body | throwError "unsupported classAccessorKeys token"
  let some p := ClassAccessorKeys.parse ts | throwError "unsupported classAccessorKeys script"
  return Lean.toExpr (ts,p)

elab "classDynamicSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ClassDynamic.lexAll body | throwError "unsupported classDynamic token"
  let some p := ClassDynamic.parse ts | throwError "unsupported classDynamic script"
  return Lean.toExpr (ts,p)

elab "classDynamicPropertiesSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ClassDynamic.lexAll body | throwError "unsupported classDynamicProperties token"
  let some p := ClassDynamic.parse ts | throwError "unsupported classDynamicProperties script"
  return Lean.toExpr (ts,p)

elab "classArraySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ClassArray.lexAll body | throwError "unsupported classArray token"
  let some p := ClassArray.parse ts | throwError "unsupported classArray script"
  return Lean.toExpr (ts,p)

elab "classArrayCompareSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ClassArray.lexAll body | throwError "unsupported classArrayCompare token"
  let some p := ClassArray.parse ts | throwError "unsupported classArrayCompare script"
  return Lean.toExpr (ts,p)

elab "classBoxedSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ClassBoxed.lexAll body | throwError "unsupported classBoxed token"
  let some p := ClassBoxed.parse ts | throwError "unsupported classBoxed script"
  return Lean.toExpr (ts,p)

elab "classBoxedPropertiesSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ClassBoxed.lexAll body | throwError "unsupported classBoxedProperties token"
  let some p := ClassBoxed.parse ts | throwError "unsupported classBoxedProperties script"
  return Lean.toExpr (ts,p)

elab "keyedTableSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := KeyedTable.lexAll body | throwError "unsupported keyedTable token"
  let some p := KeyedTable.parse ts | throwError "unsupported keyedTable script"
  return Lean.toExpr (ts,p)

elab "keyedIteratorSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := KeyedIterator.lexAll body | throwError "unsupported keyedIterator token"
  let some p := KeyedIterator.parse ts | throwError "unsupported keyedIterator script"
  return Lean.toExpr (ts,p)

elab "keyedEachSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := KeyedEach.lexAll body | throwError "unsupported keyedEach token"
  let some p := KeyedEach.parse ts | throwError "unsupported keyedEach script"
  return Lean.toExpr (ts,p)

elab "keyedEachSloppySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := KeyedEach.lexAll body | throwError "unsupported keyedEachSloppy token"
  let some p := KeyedEach.parse ts | throwError "unsupported keyedEachSloppy script"
  return Lean.toExpr (ts,p)

elab "keyedEachStrictSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := KeyedEach.lexAll body | throwError "unsupported keyedEachStrict token"
  let some p := KeyedEach.parse ts | throwError "unsupported keyedEachStrict script"
  return Lean.toExpr (ts,p)
