import ReplayBasis
import JModelModuleIndirect
import JModelModuleEval
import JModelModuleUpdate
import JModelModuleCycle
import JModelModuleErrored
import JModelModuleCoerce
import JModelModuleAbruptArgument
import JModelModuleIntrinsic
import JModelModuleDelegated
import JModelModuleInvoke
import JModelModuleReuse
import JModelModuleOnce
import JModelModuleStreams
import JModelModuleThis
import JModelModuleMeta
import JModelModuleDeferredLeaf
import Test262DynamicClock
import Test262DynamicCovered
import Test262DynamicUnary
import Test262DynamicMeta
import Test262DynamicThis
import Test262DynamicYieldStar
import Test262DynamicCycle
import Test262DynamicUpdate
import Test262DynamicEval
import Test262DynamicIndirect
import Test262DynamicCoerce
import Test262DynamicErrored
import Test262DynamicStreams
import Test262DynamicOnce
import Test262DynamicIntrinsic
import Test262DynamicArgumentAbrupt
import Test262DynamicReuse
import Test262DynamicInvoke
import Test262DynamicOptionOrder
import Test262DynamicOptionLoad
import Test262DynamicOptionAbrupt
import Test262DynamicOptionFault
import Test262DynamicArgument
import Test262DynamicDormant
import Test262DynamicDeferred
import Test262DynamicSourceObjectProof
import Test262DynamicLeaf
import Test262DynamicDiagnostic
import Test262ModuleSyntax
import FlowDynamicDormantFile
import FlowDynamicLeafFile
import FlowDynamicSourceObjectFile
import FlowDynamicDiagnosticCompare
import FlowDynamicArgumentFile
import FlowDynamicOptionAbrupt
import FlowDynamicOptionFaultFile
import FlowDynamicOptionLoadFile
import FlowDynamicOptionOrderFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 4096
open JsProof.Test262
def echoGraph (files : List Modules.File) : IO Unit := do
  let data := files.toArray.map fun f => Lean.Json.arr #[.str f.name, .str f.source]
  IO.println ("source " ++ (Lean.Json.arr data).compress)
