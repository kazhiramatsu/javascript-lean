import ReplayBasis
import JModelModule
import JModelModuleSourceIndirect
import JModelModuleSourceRefusal
import JModelModuleSourceAwait
import JModelModuleDeferredReject
import JModelModuleLocal
import JModelModuleFailure
import JModelModuleMissing
import JModelModuleMirror
import JModelModuleIdentity
import JModelModuleCoordination
import JModelModuleDeferredDelivery
import JModelModulePayload
import JModelModuleSchedule
import JModelModuleCache
import JModelModuleImportValues
import JModelModuleImportFailure
import JModelModuleImportCatch
import JModelModuleDfs
import JModelModuleOverlap
import JModelModuleResource
import JModelModuleObject
import JModelModuleShadow
import JModelModuleClient
import JModelModuleChain
import JModelModuleSync
import JModelModuleSourceExport
import JModelModuleSourceRealm
import JModelModuleJSON
import Test262Module
import Test262ModuleLocal
import Test262LiveRun
import Test262ModuleGlobalPass
import Test262TlaPass
import Test262ModuleAsync
import Test262ModuleJobs
import Test262ModuleTree
import Test262ModuleDynamic
import Test262DynamicSource
import Test262DynamicDeferredAbrupt
import Test262ModuleThen
import Test262ModuleBindings
import Test262ModuleSourceIndirect
import Test262ModuleSourceRefusal
import Test262ModuleSourceAwait
import Test262ModuleDeferredProof
import Test262ModuleSync
import Test262ModuleClient
import Test262ModuleChain
import Test262ModuleShadow
import Test262ModuleObject
import Test262ModuleResource
import Test262ModuleOverlap
import Test262ModuleDfs
import Test262ModuleImportValues
import Test262ModuleImportFailure
import Test262ModuleImportCatch
import Test262ModuleCache
import Test262ModuleTraversal
import Test262ModuleSchedule
import Test262ModulePayload
import Test262ModuleDelivery
import Test262ModuleCoordination
import Test262ModuleIdentity
import Test262ModuleMirror
import Test262ModuleFailure
import Test262ModuleMissing
import Test262ModuleSourceExport
import Test262ModuleSourceRealmProof
import Test262ModuleJSON
import FlowModuleDynamicFile
import FlowDynamicSourceFile
import FlowModuleThenFile
import FlowModuleGlobalFile
import FlowModuleBindingsFile
import FlowModuleDeferredFile
import FlowModuleAsyncFile
import FlowModuleJobsFile
import FlowModuleTreeFile
import FlowTlaFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "moduleLocalSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ModuleLocal.lexAll body | throwError "unsupported module token"
  let some program := ModuleLocal.parse ts | throwError "unsupported module declaration"
  return Lean.toExpr (ts, program)

elab "moduleAwaitSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ModuleAwait.lexAll body | throwError "unsupported module token"
  let some program := ModuleAwait.parse ts | throwError "unsupported top-level await statement"
  return Lean.toExpr (ts, program)

elab "moduleAsyncSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ModuleAsync.lexAll body | throwError "unsupported module token"
  let some program := ModuleAsync.parse ts | throwError "unsupported top-level await statement"
  return Lean.toExpr (ts, program)

elab "moduleJobsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ModuleJobs.lexAll body | throwError "unsupported module token"
  let some program := ModuleJobs.parse ts | throwError "unsupported module job schedule"
  return Lean.toExpr (ts, program)

elab "overlapRoot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let some ts := Modules.tokenizeModule body | throwError "unsupported module tokens"
  let some syntaxTree := ModuleOverlap.Read.root ts | throwError "unsupported module syntax"
  return Lean.ShareCommon.shareCommon (Lean.toExpr syntaxTree)

elab "overlapBody%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let some ts := Modules.tokenizeModule body | throwError "unsupported module tokens"
  let some syntaxTree := ModuleOverlap.Read.body ts | throwError "unsupported module syntax"
  return Lean.ShareCommon.shareCommon (Lean.toExpr syntaxTree)

def echoGraph (files : List Modules.File) : IO Unit := do
  let data := files.toArray.map fun f => Lean.Json.arr #[.str f.name, .str f.source]
  IO.println ("source " ++ (Lean.Json.arr data).compress)
