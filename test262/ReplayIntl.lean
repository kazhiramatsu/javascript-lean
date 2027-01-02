import ReplayBasis
import JModelDataSlotIntl
import JModelIntlGetterFile
import JModelIntlBrandFile
import Test262IntlBound
import Test262IntlParent
import Test262IntlBuiltin
import Test262IntlBrand
import Test262IntlGetter
import Test262IntlSurface
import Test262IntlProperty
import FlowTemporalPropertyIntl

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "intlPropertySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IntlProperty.lexAll body | throwError "unsupported intlProperty token"
  let some p := IntlProperty.parse ts | throwError "unsupported intlProperty program"
  return Lean.toExpr (ts,p)

elab "intlSurfaceSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IntlSurface.lexAll body | throwError "unsupported intlSurface token"
  let some p := IntlSurface.parse ts | throwError "unsupported intlSurface program"
  return Lean.toExpr (ts,p)

elab "intlGetterSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IntlGetter.lexAll body | throwError "unsupported intlGetter token"
  let some p := IntlGetter.parse ts | throwError "unsupported intlGetter program"
  return Lean.toExpr (ts,p)

elab "intlBrandSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IntlBrand.lexAll body | throwError "unsupported intlBrand token"
  let some p := IntlBrand.parse ts | throwError "unsupported intlBrand program"
  return Lean.toExpr (ts,p)

elab "intlBuiltinSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IntlBuiltin.lexAll body | throwError "unsupported intlBuiltin token"
  let some p := IntlBuiltin.parse ts | throwError "unsupported intlBuiltin program"
  return Lean.toExpr (ts,p)

elab "intlParentSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IntlParent.lexAll body | throwError "unsupported intlParent token"
  let some p := IntlParent.parse ts | throwError "unsupported intlParent program"
  return Lean.toExpr (ts,p)

elab "intlBoundSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IntlBound.lexAll body | throwError "unsupported intlBound token"
  let some p := IntlBound.parse ts | throwError "unsupported intlBound program"
  return Lean.toExpr (ts,p)
