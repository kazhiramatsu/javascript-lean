import ReplayBasis
import Test262Spread
import Test262Copy
import Test262Super
import Test262Computed
import Test262ClassElements
import Test262ComputedYield
import Test262ComputedDecimal
import FlowClassComputedFile
import FlowClassDecimalFile
import FlowClassElementsFile
import FlowClassYieldFile
import FlowClassSpreadFile
import FlowClassSuperItemsFile
import FlowClassCopyFile
import FlowClassSuperFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "spreadSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := SpreadScripts.lexAll body | throwError "unsupported token"
  let some ss := SpreadScripts.parse ts | throwError "unsupported spread program"
  return Lean.toExpr (ts, ss)

elab "copySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := CopyScripts.lexAll body | throwError "unsupported token"
  let some ss := CopyScripts.parse ts | throwError "unsupported object spread program"
  return Lean.toExpr (ts, ss)

elab "superSnapshot%" mode:str filename:str : term => do
  let profile : SuperScripts.Profile ← match mode.getString with
    | "SuperItems" => pure .items
    | "SuperCopy" => pure (.record .plain)
    | "SuperProperty" => pure (.record .properties)
    | "SuperCompare" => pure (.record .compare)
    | _ => throwError "unsupported super profile"
  let body ← IO.FS.readFile filename.getString
  let .ok ts := SuperScripts.lexAll profile body | throwError "unsupported token"
  let some ss := SuperScripts.parse profile ts | throwError "unsupported super call"
  return Lean.toExpr (ts, ss)

elab "classComputedSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := Classes.WithComputed.lexAll body | throwError "unsupported computed-name token"
  let some p := Classes.WithComputed.parse ts | throwError "unsupported computed-name script"
  return Lean.toExpr (ts,p)

elab "classElementsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := Classes.Elements.lexAll body | throwError "unsupported class-element token"
  let some p := Classes.Elements.parse ts | throwError "unsupported class-element script"
  return Lean.toExpr (ts,p)

elab "computedYieldSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := Classes.YieldKeys.lexAll body | throwError "unsupported computedYield token"
  let some p := Classes.YieldKeys.parse ts | throwError "unsupported computedYield script"
  return Lean.toExpr (ts,p)

elab "computedDecimalSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := Classes.DecimalKeys.lexAll body | throwError "unsupported computedDecimal token"
  let some p := Classes.DecimalKeys.parse ts | throwError "unsupported computedDecimal script"
  return Lean.toExpr (ts,p)
