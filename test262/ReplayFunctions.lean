import ReplayBasis
import JModelAsyncNative
import Test262AsyncRendering
import Test262AsyncNative
import Test262AsyncSourceText
import Test262ArgumentDefaults
import Test262ParameterScope
import Test262ScopeEval
import Test262ArgumentCalls
import Test262FunctionMetadata
import FlowMetadataFile
import Test262FunctionForbidden
import FlowArgumentCallsFile
import FlowFunctionForbiddenFile
import FlowAsyncSourceTextFile
import FlowClassArgFile
import FlowParameterScopeFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "argumentDefaultsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ArgumentDefaults.lexAll body | throwError "unsupported argumentDefaults token"
  let some p := ArgumentDefaults.parse ts | throwError "unsupported argumentDefaults script"
  return Lean.toExpr (ts,p)

elab "parameterScopeSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ParameterScope.lexAll body | throwError "unsupported parameterScope token"
  let some p := ParameterScope.parse ts | throwError "unsupported parameterScope script"
  return Lean.toExpr (ts,p)

elab "scopeEvalSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ScopeEval.lexAll body | throwError "unsupported scopeEval token"
  let some p := ScopeEval.parse ts | throwError "unsupported scopeEval script"
  return Lean.toExpr (ts,p)

elab "argumentCallsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ArgumentCalls.lexAll body | throwError "unsupported argument list token"
  let some p := ArgumentCalls.parse ts | throwError "unsupported call script"
  return Lean.toExpr (ts,p)

elab "functionMetadataSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := FunctionMetadata.lexAll body | throwError "unsupported functionMetadata token"
  let some p := FunctionMetadata.parse ts | throwError "unsupported functionMetadata script"
  return Lean.toExpr (ts,p)

elab "functionForbiddenSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := FunctionRestricted.lexAll body | throwError "unsupported functionForbidden token"
  let some p := FunctionRestricted.parse ts | throwError "unsupported functionForbidden script"
  return Lean.toExpr (ts,p)

elab "asyncSourceTextSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncSourceText.lexAll body | throwError "unsupported asyncSourceText token"
  let some p := AsyncSourceText.parse ts | throwError "unsupported asyncSourceText script"
  return Lean.toExpr (ts,p)

elab "asyncNativeSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncNative.lexAll body | throwError "unsupported asyncNative token"
  let some p := AsyncNative.parse ts | throwError "unsupported asyncNative script"
  return Lean.toExpr (ts,p)

elab "asyncRenderingSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncRendering.lexAll body | throwError "unsupported asyncRendering token"
  let some p := AsyncRendering.parse ts | throwError "unsupported asyncRendering script"
  return Lean.toExpr (ts,p)
