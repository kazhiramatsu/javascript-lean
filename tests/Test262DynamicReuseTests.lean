import Test262DynamicReuse
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.DynamicReuse.Tests
private def dep : Modules.File := ⟨"./m.js","export var v=7; export {v as w} from './m.js';"⟩
private def graph (s : String) : List Modules.File := [⟨"./main.js",s⟩,dep]

private def beginAll := "Promise.all([import('./m.js'),import('./m.js'),]).then(([u,v])=>{assert.sameValue(u,v);"
private def finishAll := "}).then($DONE,$DONE);"
private def includeNS := "import * as space from './m.js';"
private def useNS := "assert.sameValue(u,space);assert.sameValue(v,space);"
private def whole := includeNS ++ beginAll ++ useNS ++ finishAll

theorem same_live : ModulePass (graph whole) := moduleSound (by kernel_rfl)

theorem async_script : ∀ strict, Pass .sameNamespace strict (graph (beginAll ++ finishAll)) :=
  sound (by kernel_rfl)

private def properties (x : String) :=
  "assert.sameValue(" ++ x ++ ".constructor,Promise);assert.sameValue(Object.getPrototypeOf(" ++ x ++ "),Promise.prototype);"
private def declarations := "const x=import('./m.js');const y=import('./m.js');"
private def compareXY := "assert.notSameValue(x,y);"
private def direct := declarations ++ compareXY ++ properties "x" ++ properties "y"

theorem fresh_objects : ∀ strict, Pass .identity strict (graph direct) := sound (by kernel_rfl)
theorem reused_binding : check .identity
    (graph (declarations ++ "assert.notSameValue(x,x);" ++ properties "x" ++ properties "y")) =
      false := by kernel_rfl
theorem prototype_wrong : check .identity (graph (declarations ++ compareXY ++
    properties "x" ++ properties "x")) = false := by kernel_rfl
theorem different_path : check .sameNamespace
    (graph ("Promise.all([import('./m.js'),import('./b.js'),]).then(([u,v])=>{assert.sameValue(u,v);" ++
      finishAll)) = false := by kernel_rfl
theorem mixed : check .sameNamespace (graph whole) = false := by kernel_rfl
theorem wrong_goal : moduleCheck (graph (beginAll ++ finishAll)) = false := by kernel_rfl
theorem wrong_static : moduleCheck (graph
    ("import * as space from './b.js';" ++ beginAll ++ useNS ++ finishAll)) = false := by kernel_rfl
theorem shadow : moduleCheck (graph
    ("import * as u from './m.js';" ++ beginAll ++
      "assert.sameValue(u,u);assert.sameValue(v,u);" ++ finishAll)) = false := by kernel_rfl
theorem unobserved : moduleCheck (graph (includeNS ++ beginAll ++ finishAll)) = false :=
  by kernel_rfl
theorem malformed_arrow : check .sameNamespace (graph
    ("Promise.all([import('./m.js'),import('./m.js'),]).then(([u,v])\n=>{assert.sameValue(u,v);" ++
      finishAll)) = false := by kernel_rfl
theorem no_result : check .sameNamespace
    [⟨"main",beginAll ++ finishAll⟩,⟨"./m.js","export var then=1;"⟩] = false := by kernel_rfl

end JsProof.Test262.DynamicReuse.Tests

#print axioms JsProof.Test262.DynamicReuse.Goal
#print axioms JsProof.Test262.DynamicReuse.Goal.entry
#print axioms JsProof.Test262.DynamicReuse.header
#print axioms JsProof.Test262.DynamicReuse.Goal.graph
#print axioms JsProof.Test262.DynamicReuse.Goal.order
#print axioms JsProof.Test262.DynamicReuse.Goal.location
#print axioms JsProof.Test262.DynamicReuse.Cache
#print axioms JsProof.Test262.DynamicReuse.load
#print axioms JsProof.Test262.DynamicReuse.Loaded
#print axioms JsProof.Test262.DynamicReuse.loaded
#print axioms JsProof.Test262.DynamicReuse.Loaded.same
#print axioms JsProof.Test262.DynamicReuse.Paths
#print axioms JsProof.Test262.DynamicReuse.Paths.matchName
#print axioms JsProof.Test262.DynamicReuse.ordinary
#print axioms JsProof.Test262.DynamicReuse.issue
#print axioms JsProof.Test262.DynamicReuse.last
#print axioms JsProof.Test262.DynamicReuse.fresh
#print axioms JsProof.Test262.DynamicReuse.blank
#print axioms JsProof.Test262.DynamicReuse.subscribe
#print axioms JsProof.Test262.DynamicReuse.registration
#print axioms JsProof.Test262.DynamicReuse.Issued
#print axioms JsProof.Test262.DynamicReuse.issued
#print axioms JsProof.Test262.DynamicReuse.objectId
#print axioms JsProof.Test262.DynamicReuse.heap
#print axioms JsProof.Test262.DynamicReuse.PromiseView
#print axioms JsProof.Test262.DynamicReuse.properties
#print axioms JsProof.Test262.DynamicReuse.NoHandlers
#print axioms JsProof.Test262.DynamicReuse.Issued.delivered
#print axioms JsProof.Test262.DynamicReuse.Distinguished
#print axioms JsProof.Test262.DynamicReuse.Issued.distinguished
#print axioms JsProof.Test262.DynamicReuse.deref
#print axioms JsProof.Test262.DynamicReuse.binding
#print axioms JsProof.Test262.DynamicReuse.compare
#print axioms JsProof.Test262.DynamicReuse.dereferenced
#print axioms JsProof.Test262.DynamicReuse.same_binding
#print axioms JsProof.Test262.DynamicReuse.compared
#print axioms JsProof.Test262.DynamicReuse.Reused
#print axioms JsProof.Test262.DynamicReuse.reused
#print axioms JsProof.Test262.DynamicReuse.Read.literal
#print axioms JsProof.Test262.DynamicReuse.Read.declaration
#print axioms JsProof.Test262.DynamicReuse.Read.message
#print axioms JsProof.Test262.DynamicReuse.Read.compare
#print axioms JsProof.Test262.DynamicReuse.Read.properties
#print axioms JsProof.Test262.DynamicReuse.Read.fresh
#print axioms JsProof.Test262.DynamicReuse.Read.assertions
#print axioms JsProof.Test262.DynamicReuse.Read.pair
#print axioms JsProof.Test262.DynamicReuse.Read.header
#print axioms JsProof.Test262.DynamicReuse.Read.header_read
#print axioms JsProof.Test262.DynamicReuse.Read.imported
#print axioms JsProof.Test262.DynamicReuse.Read.ModuleBody
#print axioms JsProof.Test262.DynamicReuse.Read.moduleRead
#print axioms JsProof.Test262.DynamicReuse.Read.moduleParsed
#print axioms JsProof.Test262.DynamicReuse.Read.Reader
#print axioms JsProof.Test262.DynamicReuse.Read.script
#print axioms JsProof.Test262.DynamicReuse.Read.ScriptBody
#print axioms JsProof.Test262.DynamicReuse.Read.scriptParsed
#print axioms JsProof.Test262.DynamicReuse.Kind
#print axioms JsProof.Test262.DynamicReuse.Kind.reader
#print axioms JsProof.Test262.DynamicReuse.Published
#print axioms JsProof.Test262.DynamicReuse.Kind.Observation
#print axioms JsProof.Test262.DynamicReuse.check
#print axioms JsProof.Test262.DynamicReuse.Completed
#print axioms JsProof.Test262.DynamicReuse.Pass
#print axioms JsProof.Test262.DynamicReuse.cacheOf
#print axioms JsProof.Test262.DynamicReuse.sound
#print axioms JsProof.Test262.DynamicReuse.moduleCheck
#print axioms JsProof.Test262.DynamicReuse.ModuleCompleted
#print axioms JsProof.Test262.DynamicReuse.ModulePass
#print axioms JsProof.Test262.DynamicReuse.moduleSound
#print axioms JsProof.Test262.DynamicReuse.ModuleCompleted.shared
#print axioms JsProof.Test262.DynamicReuse.Tests.same_live
#print axioms JsProof.Test262.DynamicReuse.Tests.async_script
#print axioms JsProof.Test262.DynamicReuse.Tests.fresh_objects
#print axioms JsProof.Test262.DynamicReuse.Tests.reused_binding
#print axioms JsProof.Test262.DynamicReuse.Tests.prototype_wrong
#print axioms JsProof.Test262.DynamicReuse.Tests.different_path
#print axioms JsProof.Test262.DynamicReuse.Tests.mixed
#print axioms JsProof.Test262.DynamicReuse.Tests.wrong_goal
#print axioms JsProof.Test262.DynamicReuse.Tests.wrong_static
#print axioms JsProof.Test262.DynamicReuse.Tests.shadow
#print axioms JsProof.Test262.DynamicReuse.Tests.unobserved
#print axioms JsProof.Test262.DynamicReuse.Tests.malformed_arrow
#print axioms JsProof.Test262.DynamicReuse.Tests.no_result
