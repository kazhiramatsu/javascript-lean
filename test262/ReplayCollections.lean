import ReplayBasis
import Test262WeakFresh
import Test262WeakConstruct
import Test262WeakTarget
import Test262WeakLife
import Test262KeyedExtras
import Test262KeyedRequest
import Test262KeyedInsert
import Test262KeyedGroup
import Test262KeyedShape
import Test262KeyedAdder
import Test262KeyedConstructor
import Test262KeyedEffects
import Test262KeyedLike
import Test262KeyedCombine
import Test262KeyedRecord
import Test262KeyedEach
import Test262KeyedIterator
import Test262KeyedTable
import Test262KeyedBrand

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "keyedBrandSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := KeyedBrand.lexAll body | throwError "unsupported keyedBrand token"
  let some p := KeyedBrand.parse ts | throwError "unsupported keyedBrand script"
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

elab "keyedRecordSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := KeyedRecord.lexAll body | throwError "unsupported keyedRecord token"
  let some p := KeyedRecord.parse ts | throwError "unsupported keyedRecord script"
  return Lean.toExpr (ts,p)

elab "keyedCombineSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := KeyedCombine.lexAll body | throwError "unsupported keyedCombine token"
  let some p := KeyedCombine.parse ts | throwError "unsupported keyedCombine script"
  return Lean.toExpr (ts,p)

elab "keyedCombineArraySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := KeyedCombine.lexAll body | throwError "unsupported keyedCombineArray token"
  let some p := KeyedCombine.parse ts | throwError "unsupported keyedCombineArray script"
  return Lean.toExpr (ts,p)

elab "keyedLikeSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := KeyedLike.lexAll body | throwError "unsupported keyedLike token"
  let some p := KeyedLike.parse ts | throwError "unsupported keyedLike script"
  return Lean.toExpr (ts,p)

elab "keyedLikeArraySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := KeyedLike.lexAll body | throwError "unsupported keyedLikeArray token"
  let some p := KeyedLike.parse ts | throwError "unsupported keyedLikeArray script"
  return Lean.toExpr (ts,p)

elab "keyedEffectsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := KeyedEffects.lexAll body | throwError "unsupported keyedEffects token"
  let some p := KeyedEffects.parse ts | throwError "unsupported keyedEffects script"
  return Lean.toExpr (ts,p)

elab "keyedEffectsArraySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := KeyedEffects.lexAll body | throwError "unsupported keyedEffectsArray token"
  let some p := KeyedEffects.parse ts | throwError "unsupported keyedEffectsArray script"
  return Lean.toExpr (ts,p)

elab "keyedConstructorSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := KeyedConstructor.lexAll body | throwError "unsupported keyedConstructor token"
  let some p := KeyedConstructor.parse ts | throwError "unsupported keyedConstructor script"
  return Lean.toExpr (ts,p)

elab "keyedAdderSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := KeyedAdder.lexAll body | throwError "unsupported keyedAdder token"
  let some p := KeyedAdder.parse ts | throwError "unsupported keyedAdder script"
  return Lean.toExpr (ts,p)

elab "keyedAdderArraySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := KeyedAdder.lexAll body | throwError "unsupported keyedAdderArray token"
  let some p := KeyedAdder.parse ts | throwError "unsupported keyedAdderArray script"
  return Lean.toExpr (ts,p)

elab "keyedShapeSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := KeyedShape.lexAll body | throwError "unsupported keyedShape token"
  let some p := KeyedShape.parse ts | throwError "unsupported keyedShape script"
  return Lean.toExpr (ts,p)

elab "keyedShapePropertiesSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := KeyedShape.lexAll body | throwError "unsupported keyedShapeProperties token"
  let some p := KeyedShape.parse ts | throwError "unsupported keyedShapeProperties script"
  return Lean.toExpr (ts,p)

elab "keyedShapeConstructorsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := KeyedShape.lexAll body | throwError "unsupported keyedShapeConstructors token"
  let some p := KeyedShape.parse ts | throwError "unsupported keyedShapeConstructors script"
  return Lean.toExpr (ts,p)

elab "keyedGroupSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := KeyedGroup.lexAll body | throwError "unsupported keyedGroup token"
  let some p := KeyedGroup.parse ts | throwError "unsupported keyedGroup script"
  return Lean.toExpr (ts,p)

elab "keyedGroupArraySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := KeyedGroup.lexAll body | throwError "unsupported keyedGroupArray token"
  let some p := KeyedGroup.parse ts | throwError "unsupported keyedGroupArray script"
  return Lean.toExpr (ts,p)

elab "keyedGroupStrictSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := KeyedGroup.lexAll body | throwError "unsupported keyedGroupStrict token"
  let some p := KeyedGroup.parse ts | throwError "unsupported keyedGroupStrict script"
  return Lean.toExpr (ts,p)

elab "keyedInsertSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := KeyedInsert.lexAll body | throwError "unsupported keyedInsert token"
  let some p := KeyedInsert.parse ts | throwError "unsupported keyedInsert script"
  return Lean.toExpr (ts,p)

elab "keyedInsertPropertiesSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := KeyedInsert.lexAll body | throwError "unsupported keyedInsertProperties token"
  let some p := KeyedInsert.parse ts | throwError "unsupported keyedInsertProperties script"
  return Lean.toExpr (ts,p)

elab "keyedInsertConstructorsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := KeyedInsert.lexAll body | throwError "unsupported keyedInsertConstructors token"
  let some p := KeyedInsert.parse ts | throwError "unsupported keyedInsertConstructors script"
  return Lean.toExpr (ts,p)

elab "keyedRequestSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := KeyedRequest.lexAll body | throwError "unsupported keyedRequest token"
  let some p := KeyedRequest.parse ts | throwError "unsupported keyedRequest script"
  return Lean.toExpr (ts,p)

elab "keyedRequestStrictSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := KeyedRequest.lexAll body | throwError "unsupported keyedRequestStrict token"
  let some p := KeyedRequest.parse ts | throwError "unsupported keyedRequestStrict script"
  return Lean.toExpr (ts,p)

elab "keyedExtrasSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := KeyedExtras.lexAll body | throwError "unsupported keyedExtras token"
  let some p := KeyedExtras.parse ts | throwError "unsupported keyedExtras script"
  return Lean.toExpr (ts,p)

elab "keyedExtrasArraySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := KeyedExtras.lexAll body | throwError "unsupported keyedExtrasArray token"
  let some p := KeyedExtras.parse ts | throwError "unsupported keyedExtrasArray script"
  return Lean.toExpr (ts,p)

elab "keyedExtrasDynamicSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := KeyedExtras.lexAll body | throwError "unsupported keyedExtrasDynamic token"
  let some p := KeyedExtras.parse ts | throwError "unsupported keyedExtrasDynamic script"
  return Lean.toExpr (ts,p)

elab "weakLifeSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := WeakLife.lexAll body | throwError "unsupported weakLife token"
  let some p := WeakLife.parse ts | throwError "unsupported weakLife script"
  return Lean.toExpr (ts,p)

elab "weakTargetSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := WeakTarget.lexAll body | throwError "unsupported weakTarget token"
  let some p := WeakTarget.parse ts | throwError "unsupported weakTarget script"
  return Lean.toExpr (ts,p)

elab "weakConstructSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := WeakConstruct.lexAll body | throwError "unsupported weakConstruct token"
  let some p := WeakConstruct.parse ts | throwError "unsupported weakConstruct script"
  return Lean.toExpr (ts,p)

elab "weakFreshSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := WeakFresh.lexAll body | throwError "unsupported weakFresh token"
  let some p := WeakFresh.parse ts | throwError "unsupported weakFresh script"
  return Lean.toExpr (ts,p)
