import ReplayBasis
import Test262Suppression
import Test262SuppressionProperties
import Test262SuppressionConstructor
import Test262SuppressionRealmCase

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "suppressionSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := Suppression.lexAll body | throwError "unsupported suppression token"
  let some p := Suppression.parse ts | throwError "unsupported suppression program"
  return Lean.toExpr (ts,p)

elab "suppressionPropertiesSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := SuppressionProperties.lexAll body | throwError "unsupported suppressionProperties token"
  let some p := SuppressionProperties.parse ts | throwError "unsupported suppressionProperties program"
  return Lean.toExpr (ts,p)

elab "suppressionConstructorSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := SuppressionConstructor.lexAll body | throwError "unsupported suppressionConstructor token"
  let some p := SuppressionConstructor.parse ts | throwError "unsupported suppressionConstructor program"
  return Lean.toExpr (ts,p)

elab "suppressionRealmCaseSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := SuppressionRealmCase.lexAll body | throwError "unsupported suppressionRealmCase token"
  let some p := SuppressionRealmCase.parse ts | throwError "unsupported suppressionRealmCase program"
  return Lean.toExpr (ts,p)
