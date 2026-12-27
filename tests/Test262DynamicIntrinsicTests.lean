import Test262Reflexivity
import Test262DynamicIntrinsic
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 4000000

namespace JsProof.Test262.DynamicIntrinsic.Tests

private def graph (s : String) : List Modules.File :=
  [⟨"./driver.js",s⟩,⟨"./dep.js","export var alpha = 3;"⟩]

private def save := "const saved=Promise;"
private def write := "fnGlobalObject().Promise=function(){throw 'bad';};"
private def load := "const obj=import('./dep.js');"
private def header := save ++ write ++ load
private def ctor := "assert.sameValue(obj.constructor,saved);"
private def proto := "assert.sameValue(Object.getPrototypeOf(obj),saved.prototype);"
private def inheritedCheck (k : String) :=
  "assert.sameValue(obj." ++ k ++ ",saved.prototype." ++ k ++ ");"
private def absent (k : String) :=
  "assert.sameValue(Object.prototype.hasOwnProperty.call(obj,'" ++ k ++ "'),false);"
private def methods := inheritedCheck "then" ++ inheritedCheck "catch" ++ inheritedCheck "finally"
private def checks := absent "then" ++ absent "catch" ++ absent "finally"
private def tests := ctor ++ proto ++ methods ++ checks
private def source := header ++ tests

theorem accepted : ∀ strict, Pass strict (graph source) := sound (by kernel_rfl)
theorem wrong : check (graph (header ++ "assert.sameValue(obj.constructor,Promise);" ++
    proto ++ methods ++ checks)) = false := by kernel_rfl
theorem missing_write : check (graph (save ++ load ++ tests)) = false := by kernel_rfl
theorem wrong_call : check (graph (save ++
    "fnGlobalObject().Promise=function(){return 'bad';};" ++ load ++ tests)) = false :=
  by kernel_rfl
theorem illegal_throw : check (graph (save ++
    "fnGlobalObject().Promise=function(){throw/*\n*/'bad';};" ++ load ++ tests)) = false :=
  by kernel_rfl
theorem helper_tdz : check (graph (save ++ write ++ "const fnGlobalObject=import('./dep.js');" ++
    tests)) = false := by kernel_rfl
theorem helper : free "fnGlobalObject" = false := by kernel_rfl
theorem storage : free "__globalObject" = false := by kernel_rfl
theorem extra : check (graph (source ++ "obj.catch(saved);")) = false := by kernel_rfl
theorem changed : check (graph (header ++ ctor ++ proto ++ methods ++ absent "then" ++
    absent "catch" ++ absent "then")) = false := by kernel_rfl
theorem wrong_dep : check [⟨"./driver.js",source⟩,⟨"./other.js",""⟩] = false := by kernel_rfl
theorem thenable : check [⟨"./driver.js",source⟩,⟨"./dep.js","export var then = 3;"⟩] = false :=
  by kernel_rfl
theorem graph_required : check [⟨"./driver.js",source⟩] = false := by kernel_rfl

end JsProof.Test262.DynamicIntrinsic.Tests

#print axioms JsProof.Test262.DynamicIntrinsic.Heap
#print axioms JsProof.Test262.DynamicIntrinsic.prototype
#print axioms JsProof.Test262.DynamicIntrinsic.globalObject
#print axioms JsProof.Test262.DynamicIntrinsic.builtin
#print axioms JsProof.Test262.DynamicIntrinsic.objectPrototype
#print axioms JsProof.Test262.DynamicIntrinsic.functionPrototype
#print axioms JsProof.Test262.DynamicIntrinsic.objectConstructor
#print axioms JsProof.Test262.DynamicIntrinsic.start
#print axioms JsProof.Test262.DynamicIntrinsic.swapped
#print axioms JsProof.Test262.DynamicIntrinsic.saveAndWrite
#print axioms JsProof.Test262.DynamicIntrinsic.Replaced
#print axioms JsProof.Test262.DynamicIntrinsic.replaced
#print axioms JsProof.Test262.DynamicIntrinsic.Program
#print axioms JsProof.Test262.DynamicIntrinsic.tail
#print axioms JsProof.Test262.DynamicIntrinsic.pending
#print axioms JsProof.Test262.DynamicIntrinsic.promiseObject
#print axioms JsProof.Test262.DynamicIntrinsic.issued
#print axioms JsProof.Test262.DynamicIntrinsic.construct
#print axioms JsProof.Test262.DynamicIntrinsic.invokeGlobal
#print axioms JsProof.Test262.DynamicIntrinsic.evaluate
#print axioms JsProof.Test262.DynamicIntrinsic.wrong_target
#print axioms JsProof.Test262.DynamicIntrinsic.intrinsic
#print axioms JsProof.Test262.DynamicIntrinsic.Method
#print axioms JsProof.Test262.DynamicIntrinsic.Method.field
#print axioms JsProof.Test262.DynamicIntrinsic.Method.identity
#print axioms JsProof.Test262.DynamicIntrinsic.objectRead
#print axioms JsProof.Test262.DynamicIntrinsic.getPrototype
#print axioms JsProof.Test262.DynamicIntrinsic.hasOwn
#print axioms JsProof.Test262.DynamicIntrinsic.compareMethod
#print axioms JsProof.Test262.DynamicIntrinsic.assertions
#print axioms JsProof.Test262.DynamicIntrinsic.script
#print axioms JsProof.Test262.DynamicIntrinsic.Inherited
#print axioms JsProof.Test262.DynamicIntrinsic.inherited
#print axioms JsProof.Test262.DynamicIntrinsic.Observed
#print axioms JsProof.Test262.DynamicIntrinsic.observed
#print axioms JsProof.Test262.DynamicIntrinsic.succeeds
#print axioms JsProof.Test262.DynamicIntrinsic.free
#print axioms JsProof.Test262.DynamicIntrinsic.same
#print axioms JsProof.Test262.DynamicIntrinsic.methodEq
#print axioms JsProof.Test262.DynamicIntrinsic.ownEq
#print axioms JsProof.Test262.DynamicIntrinsic.checks
#print axioms JsProof.Test262.DynamicIntrinsic.parse
#print axioms JsProof.Test262.DynamicIntrinsic.readSource
#print axioms JsProof.Test262.DynamicIntrinsic.decoded
#print axioms JsProof.Test262.DynamicIntrinsic.both
#print axioms JsProof.Test262.DynamicIntrinsic.check
#print axioms JsProof.Test262.DynamicIntrinsic.Completed
#print axioms JsProof.Test262.DynamicIntrinsic.Pass
#print axioms JsProof.Test262.DynamicIntrinsic.sound
#print axioms JsProof.Test262.DynamicIntrinsic.Completed.separated
#print axioms JsProof.Test262.DynamicIntrinsic.Completed.clean
#print axioms JsProof.Test262.DynamicIntrinsic.Tests.accepted
#print axioms JsProof.Test262.DynamicIntrinsic.Tests.wrong
#print axioms JsProof.Test262.DynamicIntrinsic.Tests.missing_write
#print axioms JsProof.Test262.DynamicIntrinsic.Tests.wrong_call
#print axioms JsProof.Test262.DynamicIntrinsic.Tests.illegal_throw
#print axioms JsProof.Test262.DynamicIntrinsic.Tests.helper_tdz
#print axioms JsProof.Test262.DynamicIntrinsic.Tests.helper
#print axioms JsProof.Test262.DynamicIntrinsic.Tests.storage
#print axioms JsProof.Test262.DynamicIntrinsic.Tests.extra
#print axioms JsProof.Test262.DynamicIntrinsic.Tests.changed
#print axioms JsProof.Test262.DynamicIntrinsic.Tests.wrong_dep
#print axioms JsProof.Test262.DynamicIntrinsic.Tests.thenable
#print axioms JsProof.Test262.DynamicIntrinsic.Tests.graph_required
