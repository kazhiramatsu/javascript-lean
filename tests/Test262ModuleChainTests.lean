import Test262Reflexivity
import Test262ModuleChain

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
namespace JsProof.Test262.ModuleChain.Control

def test (code : String) : String :=
  "assert.throws(TypeError,function(){void (" ++ code ++ ");});"
def request := "import('./dep.mjs')"
def calls (input : String) := test (input ++ "?.()") ++ test ("(" ++ input ++ ")?.p()")
def complete := calls "import.meta" ++ calls request
def files (source leaf : String) : List Modules.File :=
  [⟨"./calls.mjs",source⟩,⟨"./dep.mjs",leaf⟩]

theorem combined : Pass (files complete "// intentionally empty") := sound (by kernel_rfl)
theorem promise_only : Pass (files (calls request) "") := sound (by kernel_rfl)
theorem missing_request : check (files (calls "import.meta") "") = false := by kernel_rfl
theorem changed : check (files complete "throw 1;") = false := by kernel_rfl
theorem mismatch : check (files (calls "import('./missing.mjs')") "") = false := by kernel_rfl
theorem dotted : check (files (test (request ++ "?.2()")) "") = false := by kernel_rfl
theorem existing : check (files (test (request ++ "?.then()")) "") = false := by kernel_rfl
theorem not_optional : check (files (test (request ++ ".p()")) "") = false := by kernel_rfl
theorem extra : check (files (complete ++ "import('./other.js');") "") = false := by kernel_rfl
theorem unwrapped : check (files (request ++ "?.();") "") = false := by kernel_rfl
theorem too_many : check (files complete "" ++ [⟨"./other.js",""⟩]) = false := by kernel_rfl
theorem duplicate : (Jobs.deliver (Jobs.issue 3) [2,0,2,1]).isSome = true := by kernel_rfl
theorem unknown : (Jobs.deliver (Jobs.issue 3) [2,3,0]).isSome = false := by kernel_rfl

end JsProof.Test262.ModuleChain.Control

#print axioms JsProof.Test262.ModuleChain.Read.parsed
#print axioms JsProof.Test262.ModuleChain.field
#print axioms JsProof.Test262.ModuleChain.grouped
#print axioms JsProof.Test262.ModuleChain.throws
#print axioms JsProof.Test262.ModuleChain.only_type_error
#print axioms JsProof.Test262.ModuleChain.assertions
#print axioms JsProof.Test262.ModuleChain.Jobs.created
#print axioms JsProof.Test262.ModuleChain.Jobs.issued
#print axioms JsProof.Test262.ModuleChain.Jobs.settle
#print axioms JsProof.Test262.ModuleChain.Jobs.prefix_ok
#print axioms JsProof.Test262.ModuleChain.Jobs.all_orders
#print axioms JsProof.Test262.ModuleChain.supplied
#print axioms JsProof.Test262.ModuleChain.sound
#print axioms JsProof.Test262.ModuleChain.Control.combined
#print axioms JsProof.Test262.ModuleChain.Control.promise_only
#print axioms JsProof.Test262.ModuleChain.Control.missing_request
#print axioms JsProof.Test262.ModuleChain.Control.changed
#print axioms JsProof.Test262.ModuleChain.Control.mismatch
#print axioms JsProof.Test262.ModuleChain.Control.dotted
#print axioms JsProof.Test262.ModuleChain.Control.existing
#print axioms JsProof.Test262.ModuleChain.Control.not_optional
#print axioms JsProof.Test262.ModuleChain.Control.extra
#print axioms JsProof.Test262.ModuleChain.Control.unwrapped
#print axioms JsProof.Test262.ModuleChain.Control.too_many
#print axioms JsProof.Test262.ModuleChain.Control.duplicate
#print axioms JsProof.Test262.ModuleChain.Control.unknown
