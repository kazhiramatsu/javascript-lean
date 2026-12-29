import Test262Reflexivity
import Test262ModuleImportFailure

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 4100000
namespace JsProof.Test262.ModuleImportFailure.Control

def requester (expected : String) :=
  "import('./reject.js').then(()=>{throw new Test262Error('bad branch');}, (err)=>{" ++
  "assert(err instanceof TypeError);assert.sameValue(err.constructor,TypeError);" ++
  "assert.sameValue(err.message,'" ++ expected ++ "');}).then($DONE,$DONE);"

def fault (ctor text : String) := "await Promise.reject(new " ++ ctor ++ "('" ++ text ++ "'));"

def child (ctor reason : String) :=
  "export const first = await 'ready';export default " ++ fault ctor reason ++
  "export const next = " ++ fault "RangeError" "late" ++
  "export const last = " ++ fault "TypeError" "after"

def exampleFiles (source msg : String) : List Modules.File :=
  [⟨"./runner.mjs",requester msg⟩,⟨"./reject.js",source⟩]

theorem rejects : Pass (exampleFiles (child "TypeError" "stop") "stop") := sound (by kernel_rfl)
theorem first_named : Pass (exampleFiles ("export const item = " ++ fault "TypeError" "x") "x") :=
  sound (by kernel_rfl)
theorem different : check (exampleFiles (child "RangeError" "stop") "stop") = false := by kernel_rfl
theorem skipped : check (exampleFiles (child "TypeError" "stop") "after") = false := by kernel_rfl
theorem wrong : check (exampleFiles (child "TypeError" "stop") "typo") = false := by kernel_rfl
theorem no_throw : check (exampleFiles "export default await 3;" "stop") = false := by kernel_rfl
theorem duplicate : check (exampleFiles (child "TypeError" "stop" ++ "export default await 5;")
    "stop") = false := by kernel_rfl
theorem invalid_tail : check (exampleFiles (child "TypeError" "stop" ++ "export const = ;")
    "stop") = false := by kernel_rfl

end JsProof.Test262.ModuleImportFailure.Control

#print axioms JsProof.Test262.ModuleImportFailure.observed_error
#print axioms JsProof.Test262.ModuleImportFailure.instance_unique
#print axioms JsProof.Test262.ModuleImportFailure.message_unique
#print axioms JsProof.Test262.ModuleImportFailure.pending
#print axioms JsProof.Test262.ModuleImportFailure.aborted
#print axioms JsProof.Test262.ModuleImportFailure.Aborts.unique
#print axioms JsProof.Test262.ModuleImportFailure.Aborts.suffix
#print axioms JsProof.Test262.ModuleImportFailure.sound
#print axioms JsProof.Test262.ModuleImportFailure.Control.rejects
#print axioms JsProof.Test262.ModuleImportFailure.Control.first_named
#print axioms JsProof.Test262.ModuleImportFailure.Control.different
#print axioms JsProof.Test262.ModuleImportFailure.Control.skipped
#print axioms JsProof.Test262.ModuleImportFailure.Control.wrong
#print axioms JsProof.Test262.ModuleImportFailure.Control.no_throw
#print axioms JsProof.Test262.ModuleImportFailure.Control.duplicate
#print axioms JsProof.Test262.ModuleImportFailure.Control.invalid_tail
