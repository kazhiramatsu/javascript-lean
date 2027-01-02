import ReplayBasis
import JModelDateEditPair
import JModelClockFile
import JModelDateFile
import Test262DateOrder
import Test262DateValue
import Test262DateFailure
import Test262DateClip
import Test262DateSetter
import Test262DateMutation
import Test262DateGetter
import Test262DateBrand

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "dateBrandSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalLex.lexAll body | throwError "unsupported dateBrand token"
  let some p := DateBrand.parse ts | throwError "unsupported dateBrand program"
  return Lean.toExpr (ts,p)

elab "dateGetterSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalLex.lexAll body | throwError "unsupported dateGetter token"
  let some p := DateGetter.parse ts | throwError "unsupported dateGetter program"
  return Lean.toExpr (ts,p)

elab "dateMutationSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalLex.lexAll body | throwError "unsupported dateMutation token"
  let some p := DateMutation.parse ts | throwError "unsupported dateMutation program"
  return Lean.toExpr (ts,p)

elab "dateSetterSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalLex.lexAll body | throwError "unsupported dateSetter token"
  let some p := DateSetter.parse ts | throwError "unsupported dateSetter program"
  return Lean.toExpr (ts,p)

elab "dateClipSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := DateWhole.lexAll body | throwError "unsupported dateClip token"
  let some p := DateClip.parse ts | throwError "unsupported dateClip program"
  return Lean.toExpr (ts,p)

elab "dateFailureSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalLex.lexAll body | throwError "unsupported dateFailure token"
  let some p := DateFailure.parse ts | throwError "unsupported dateFailure program"
  return Lean.toExpr (ts,p)

elab "dateValueSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalLex.lexAll body | throwError "unsupported dateValue token"
  let some p := DateValue.parse ts | throwError "unsupported dateValue program"
  return Lean.toExpr (ts,p)

elab "dateOrderSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalLex.lexAll body | throwError "unsupported dateOrder token"
  let some p := DateOrder.parse ts | throwError "unsupported dateOrder program"
  return Lean.toExpr (ts,p)
