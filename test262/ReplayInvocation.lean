import ReplayBasis
import Test262ForOfSuspend
import Test262ForOfResult
import Test262ForOfClose
import Test262ForOfRead
import Test262UsingDraft
import Test262CompletionFlow
import Test262CompletionsFlatRead
import Test262AsyncGenEnter
import Test262AsyncActivation
import Test262AsyncEvalDefault
import Test262AsyncYieldMethod
import Test262AsyncYieldTicks
import Test262AsyncYieldIdentifier
import Test262AsyncYieldFlow
import Test262AsyncWithMask
import Test262AsyncNamedScope
import Test262AsyncGeneratorBrand
import Test262AsyncGeneratorGetter
import Test262AsyncGeneratorRequests
import Test262AsyncGeneratorQueue
import Test262SyncEvalParams
import Test262AsyncEvalParams
import Test262AsyncReturned

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "syncEvalParamsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := SyncEvalParams.lexAll body | throwError "unsupported token"
  let some p := SyncEvalParams.parse ts | throwError "unsupported argument declaration"
  return Lean.toExpr (ts, p)

elab "asyncEvalParamsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncEvalParams.lexAll body | throwError "unsupported token"
  let some p := AsyncEvalParams.parse true ts | throwError "unsupported argument declaration"
  return Lean.toExpr (ts, p)

elab "generatorEvalParamsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncEvalParams.lexAll body | throwError "unsupported token"
  let some p := AsyncEvalParams.parse false ts | throwError "unsupported argument declaration"
  return Lean.toExpr (ts, p)

elab "asyncReturnedSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncReturned.lexAll body | throwError "unsupported token"
  let some p := AsyncReturned.parse ts | throwError "unsupported returned function"
  return Lean.toExpr (ts, p)

elab "asyncGeneratorQueueSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncGeneratorQueue.lexAll body | throwError "unsupported token"
  let some p := AsyncGeneratorQueue.parse ts | throwError "unsupported async generator client"
  return Lean.toExpr (ts, p)

elab "asyncGeneratorRequestsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncGeneratorRequests.lexAll body | throwError "unsupported token"
  let some p := AsyncGeneratorRequests.parse false ts | throwError "unsupported async generator client"
  return Lean.toExpr (ts, p)

elab "asyncGeneratorAwaitRequestsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncGeneratorRequests.lexAll body | throwError "unsupported token"
  let some p := AsyncGeneratorRequests.parse true ts | throwError "unsupported async generator client"
  return Lean.toExpr (ts, p)

elab "asyncGeneratorGetterSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncGeneratorGetter.lexAll body | throwError "unsupported token"
  let some p := AsyncGeneratorGetter.parse ts | throwError "unsupported async generator client"
  return Lean.toExpr (ts, p)

elab "asyncGeneratorBrandSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncGeneratorBrand.lexAll body | throwError "unsupported token"
  let some p := AsyncGeneratorBrand.parse ts | throwError "unsupported async generator client"
  return Lean.toExpr (ts, p)

elab "asyncNamedScopeSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncNamedScope.lexAll body | throwError "unsupported asyncNamedScope token"
  let some p := AsyncNamedScope.parse ts | throwError "unsupported asyncNamedScope script"
  return Lean.toExpr (ts,p)

elab "asyncWithMaskSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncWithMask.lexAll body | throwError "unsupported asyncWithMask token"
  let some p := AsyncWithMask.parse ts | throwError "unsupported asyncWithMask script"
  return Lean.toExpr (ts,p)

elab "asyncYieldFlowSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncYieldFlow.lexAll body | throwError "unsupported asyncYieldFlow token"
  let some p := AsyncYieldFlow.parse ts | throwError "unsupported asyncYieldFlow script"
  return Lean.toExpr (ts,p)

elab "asyncYieldIdentifierSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncYieldIdentifier.lexAll body | throwError "unsupported asyncYieldIdentifier token"
  let some p := AsyncYieldIdentifier.parse ts | throwError "unsupported asyncYieldIdentifier script"
  return Lean.toExpr (ts,p)

elab "asyncYieldTicksSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncYieldTicks.lexAll body | throwError "unsupported asyncYieldTicks token"
  let some p := AsyncYieldTicks.parse ts | throwError "unsupported asyncYieldTicks script"
  return Lean.toExpr (ts,p)

elab "asyncYieldMethodSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncYieldMethod.lexAll body | throwError "unsupported asyncYieldMethod token"
  let some p := AsyncYieldMethod.parse ts | throwError "unsupported asyncYieldMethod script"
  return Lean.toExpr (ts,p)

elab "asyncEvalDefaultThrow%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncEvalDefault.lexAll body | throwError "unsupported asyncEvalDefault token"
  let some p := AsyncEvalDefault.parse false ts | throwError "unsupported asyncEvalDefault script"
  return Lean.toExpr (ts,p)

elab "asyncEvalDefaultReject%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncEvalDefault.lexAll body | throwError "unsupported asyncEvalDefault token"
  let some p := AsyncEvalDefault.parse true ts | throwError "unsupported asyncEvalDefault script"
  return Lean.toExpr (ts,p)

elab "asyncActivationSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncActivation.lexAll body | throwError "unsupported async activation token"
  let some p := AsyncActivation.parse ts | throwError "unsupported async function invocation"
  return Lean.toExpr (ts,p)

elab "activationFaultSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncActivation.lexAll body | throwError "unsupported activation fault token"
  return Lean.toExpr ts

elab "asyncGenEnterSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncGenEnter.lexAll body | throwError "unsupported asyncGenEnter token"
  let some p := AsyncGenEnter.parse ts | throwError "unsupported asyncGenEnter script"
  return Lean.toExpr (ts,p)

elab "completionComparisons%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := Completions.lexAll body | throwError "unsupported assertion token"
  let some xs := Completions.parse ts | throwError "invalid direct eval assertion"
  return Lean.toExpr (ts,xs)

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
