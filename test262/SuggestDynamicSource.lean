import Test262ModuleSourceIndirect
import Test262ModuleSourceRefusal
import Test262ModuleSourceAwait
import Test262DynamicDeferred
import Test262DynamicDeferredAbrupt
import Test262ModuleDeferredProof
import Test262ModuleDeferredOrder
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
import Test262ModuleComponent
import Test262ModuleCoordination
import Test262ModuleIdentity
import Test262ModuleMirror
import Test262ModuleFailure
import Test262ModuleMissing
import Test262ModuleSourceExport
import Test262ModuleSourceRealmProof
import Test262DynamicSourceObjectProof
import Test262DynamicSource
import Test262DynamicPhased
import Lean.Data.Json

set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000

open JsProof.Test262

private def select (kind header body : String) : Option String := do
  guard header.isEmpty
  if kind == "dynamicDeferredDormant" then
    if DynamicDormant.Phased.predicts .deferred body false then return kind
    if DynamicDormant.Phased.predicts .deferred body true then return "dynamicDeferredClosure"
    none
  let realm := kind == "moduleSourceRealm" || kind == "moduleSourceRealmHelper"
  let cycle := kind == "moduleDeferredCycle" || kind == "moduleDeferredCycleAsync"
  let graph := ["moduleDeferredAsync","moduleDeferredOrder","moduleDeferredSyntax"].contains kind
  let deferred := kind == "moduleDeferred" || kind == "moduleDeferredPrivate"
  let leaf := kind == "dynamicDeferredLeaf" || kind == "dynamicDeferredLeafSloppy"
  if ["moduleDeferredReject", "moduleDeferredThrow", "moduleDeferredMissing"].contains kind || ["moduleDeferredJSON", "moduleDeferredExotic", "moduleDeferredTag"].contains kind || ["moduleDeferredIdentity"].contains kind || ["moduleDeferredCoordination"].contains kind || ["moduleDeferredComponent"].contains kind || ["moduleDeferredDelivery"].contains kind || ["moduleText", "moduleBytes"].contains kind || ["moduleSchedule", "moduleScheduleCycle"].contains kind || ["moduleCache"].contains kind || ["moduleAwaitExports", "moduleThenExports", "moduleImportFailure", "moduleImportCatch"].contains kind || ["moduleDfs"].contains kind || ["moduleOverlap"].contains kind || ["moduleResourceScope", "moduleResourceHook"].contains kind || ["moduleObject"].contains kind || ["moduleShadow"].contains kind || ["moduleHelper", "moduleNoDone", "moduleDeclaration", "moduleCatch", "moduleChain"].contains kind || cycle || graph || leaf || kind == "asyncDeferredAbrupt" || realm || deferred || kind == "asyncSourceRefusal" || kind == "asyncSourceIndirect" || kind == "asyncSourceAwait" || kind == "moduleSourceExport" || kind == "asyncSourceReject" || kind == "dynamicSourceObject" || kind == "dynamicSourceObjectSloppy" then
    let .ok (.arr entries) := Lean.Json.parse body | none
    let mut files : Array Modules.File := #[]
    for pair in entries do
      let .arr #[.str path, .str source] := pair | none
      files := files.push ⟨path, source⟩
    if kind == "moduleDeferredReject" then guard (ModuleFailure.check true files.toList)
    else if kind == "moduleDeferredThrow" then guard (ModuleFailure.check false files.toList)
    else if kind == "moduleDeferredMissing" then guard (ModuleMissing.check files.toList)
    else if kind == "moduleDeferredJSON" then guard (ModuleMirror.check .json files.toList)
    else if kind == "moduleDeferredExotic" then guard (ModuleMirror.check .exotic files.toList)
    else if kind == "moduleDeferredTag" then guard (ModuleMirror.check .tag files.toList)
    else if kind == "moduleDeferredIdentity" then guard (ModuleIdentity.check files.toList)
    else if kind == "moduleDeferredCoordination" then guard (ModuleCoordination.check files.toList)
    else if kind == "moduleDeferredComponent" then guard (ModuleComponent.check files.toList)
    else if kind == "moduleDeferredDelivery" then guard (ModuleDelivery.check files.toList)
    else if kind == "moduleText" then guard (ModulePayload.check .text files.toList)
    else if kind == "moduleBytes" then guard (ModulePayload.check .bytes files.toList)
    else if kind == "moduleSchedule" then guard (ModuleSchedule.check false files.toList)
    else if kind == "moduleScheduleCycle" then guard (ModuleSchedule.check true files.toList)
    else if kind == "moduleCache" then guard (ModuleCache.check files.toList)
    else if kind == "moduleAwaitExports" then guard (ModuleImportValues.check false files.toList)
    else if kind == "moduleThenExports" then guard (ModuleImportValues.check true files.toList)
    else if kind == "moduleImportFailure" then guard (ModuleImportFailure.check files.toList)
    else if kind == "moduleImportCatch" then guard (ModuleImportCatch.check files.toList)
    else if kind == "moduleDfs" then guard (ModuleDfs.check files.toList)
    else if kind == "moduleOverlap" then guard (ModuleOverlap.check files.toList)
    else if kind == "moduleResourceScope" then guard (ModuleResource.check false files.toList)
    else if kind == "moduleResourceHook" then guard (ModuleResource.check true files.toList)
    else if kind == "moduleObject" then guard (ModuleObject.check files.toList)
    else if kind == "moduleShadow" then guard (ModuleShadow.check files.toList)
    else if kind == "moduleHelper" then guard (ModuleClient.check .helper files.toList)
    else if kind == "moduleNoDone" then guard (ModuleClient.check .noDone files.toList)
    else if kind == "moduleDeclaration" then guard (ModuleClient.check .declaration files.toList)
    else if kind == "moduleCatch" then guard (ModuleClient.check .guarded files.toList)
    else if kind == "moduleChain" then guard (ModuleChain.check files.toList)
    else if cycle then guard (ModuleSync.check (kind == "moduleDeferredCycleAsync") files.toList)
    else if graph then guard (ModuleDeferredGraph.check (kind == "moduleDeferredAsync")
      (kind != "moduleDeferredSyntax") files.toList)
    else if leaf then guard (DynamicDeferred.check (kind == "dynamicDeferredLeaf") files.toList)
    else if kind == "asyncDeferredAbrupt" then guard (DynamicDeferredAbrupt.check false files.toList)
    else if deferred then guard (ModuleDeferred.check (kind == "moduleDeferredPrivate") files.toList)
    else if kind == "asyncSourceRefusal" then guard (ModuleSourceRefusal.check files.toList)
    else if kind == "asyncSourceIndirect" then guard (ModuleSourceIndirect.check files.toList)
    else if kind == "asyncSourceAwait" then guard (ModuleSourceAwait.check files.toList)
    else if kind == "moduleSourceExport" then guard (ModuleSourceBinding.check (files.size == 4) files.toList)
    else if realm then guard (ModuleSourceRealm.check (kind == "moduleSourceRealmHelper") files.toList)
    else if kind == "asyncSourceReject" then guard (DynamicSource.check false files.toList)
    else guard (DynamicSourceObject.check (kind == "dynamicSourceObject") files.toList)
    return kind
  guard (kind == "dynamicSourceDormant")
  if DynamicDormant.Phased.predicts .source body false then return kind
  if DynamicDormant.Phased.predicts .source body true then return "dynamicSourceClosure"
  none

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let .ok (.arr #[.str id, .str kind, .str header, .str body]) := Lean.Json.parse line
      | throw (IO.userError "invalid input")
    if let some profile := select kind header body then
      IO.println (Lean.Json.arr #[.str profile, .str id]).compress
