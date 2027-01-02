import ReplayBasis
import JModelTypedFillActionsFile
import Test262TypedSetRetry
import Test262TypedSetCastResize
import Test262TypedSetCoerce
import Test262TypedFillCoerce
import Test262TypedChangeInvalid
import Test262TypedSortGate
import Test262TypedSliceAlias
import Test262TypedCtorPop
import Test262TypedCtorObject
import Test262TypedFromTruncate
import Test262TypedOfEdit
import Test262TypedFromEdit
import Test262TypedCtorNew
import FlowTypedCtorNewFile
import FlowTypedCtorObjectFile
import FlowTypedCtorPopFile
import FlowTypedFromEditFile
import FlowTypedOfEditFile
import FlowTypedFromTruncateFile
import FlowTypedSetCoerceFile
import FlowTypedSetCastResizeFile
import FlowTypedSetRetryFile
import FlowTypedSliceAliasFile
import FlowTypedChangeInvalidFile
import FlowTypedSortGateFile

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "typedCtorNewSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TypedCtorNew.lexAll body | throwError "unsupported typedCtorNew token"
  let some p := TypedCtorNew.parse ts | throwError "unsupported typedCtorNew script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))

elab "typedFromEditSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TypedFromEdit.lexAll body | throwError "unsupported typedFromEdit token"
  let some p := TypedFromEdit.parse ts | throwError "unsupported typedFromEdit script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))

elab "typedOfEditSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TypedOfEdit.lexAll body | throwError "unsupported typedOfEdit token"
  let some p := TypedOfEdit.parse ts | throwError "unsupported typedOfEdit script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))

elab "typedFromTruncateSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TypedFromTruncate.lexAll body | throwError "unsupported typedFromTruncate token"
  let some p := TypedFromTruncate.parse ts | throwError "unsupported typedFromTruncate script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))

elab "typedCtorObjectSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TypedCtorObject.lexAll body | throwError "unsupported typedCtorObject token"
  let some p := TypedCtorObject.parse ts | throwError "unsupported typedCtorObject script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))

elab "typedCtorPopSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TypedCtorPop.lexAll body | throwError "unsupported typedCtorPop token"
  let some p := TypedCtorPop.parse ts | throwError "unsupported typedCtorPop script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))

elab "typedSliceAliasSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TypedSliceAlias.lexAll body | throwError "unsupported typedSliceAlias token"
  let some p := TypedSliceAlias.parse ts | throwError "unsupported typedSliceAlias script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))

elab "typedSortGateSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TypedSortGate.lexAll body | throwError "unsupported typedSortGate token"
  let some p := TypedSortGate.parse ts | throwError "unsupported typedSortGate script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))

elab "typedChangeInvalidSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TypedChangeInvalid.lexAll body | throwError "unsupported typedChangeInvalid token"
  let some p := TypedChangeInvalid.parse ts | throwError "unsupported typedChangeInvalid script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))

elab "typedChangeBorrowSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TypedChangeInvalid.lexAll body | throwError "unsupported typedChangeBorrow token"
  let some p := TypedChangeInvalid.parse ts | throwError "unsupported typedChangeBorrow script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))

elab "typedFillCoerceSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TypedFillCoerce.lexAll body | throwError "unsupported typedFillCoerce token"
  let some p := TypedFillCoerce.parse ts | throwError "unsupported typedFillCoerce script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))

elab "typedSetCoerceSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TypedSetCoerce.lexAll body | throwError "unsupported typedSetCoerce token"
  let some p := TypedSetCoerce.parse ts | throwError "unsupported typedSetCoerce script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))

elab "typedSetCastResizeSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TypedSetCastResize.lexAll body | throwError "unsupported typedSetCastResize token"
  let some p := TypedSetCastResize.parse ts | throwError "unsupported typedSetCastResize script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))

elab "typedSetRetrySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TypedSetRetry.lexAll body | throwError "unsupported typedSetRetry token"
  let some p := TypedSetRetry.parse ts | throwError "unsupported typedSetRetry script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
