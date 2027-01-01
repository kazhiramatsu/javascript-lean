import ReplayBasis
import Test262ClassForbidden
import Test262ClassReturn
import Test262ClassGrammar
import Test262ClassBindings
import Test262ComputedAbrupt
import FlowClassForbiddenFile
import FlowClassGrammarFile
import FlowClassAbruptFile
import FlowClassReturnFile
import FlowClassBindingsFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "classForbiddenSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := Classes.Restricted.lexAll body | throwError "unsupported classForbidden token"
  let some p := Classes.Restricted.parse ts | throwError "unsupported classForbidden script"
  return Lean.toExpr (ts,p)

elab "classReturnSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := Classes.Derived.lexAll body | throwError "unsupported classReturn token"
  let some p := Classes.Derived.parse ts | throwError "unsupported classReturn script"
  return Lean.toExpr (ts,p)

elab "classGrammarSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := Classes.Grammar.lexAll body | throwError "unsupported classGrammar token"
  let some p := Classes.Grammar.parse ts | throwError "unsupported classGrammar script"
  return Lean.toExpr (ts,p)

elab "classBindingsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ClassBindings.lexAll body | throwError "unsupported classBindings token"
  let some p := ClassBindings.parse ts | throwError "unsupported classBindings script"
  return Lean.toExpr (ts,p)

elab "computedAbruptSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := Classes.KeyAbrupt.lexAll body | throwError "unsupported computedAbrupt token"
  let some p := Classes.KeyAbrupt.parse ts | throwError "unsupported computedAbrupt script"
  return Lean.toExpr (ts,p)
