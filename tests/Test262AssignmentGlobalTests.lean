import Test262AssignmentGlobal
import Test262Reflexivity

/-!
Ordinary global creation versus replacing a writable existing name.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AssignmentGlobal
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 1600000
#print axioms JsProof.Test262.AssignmentGlobal.lexAll
#print axioms JsProof.Test262.AssignmentGlobal.parse
#print axioms JsProof.Test262.AssignmentGlobal.Program.check
#print axioms JsProof.Test262.AssignmentGlobal.write_iff
#print axioms JsProof.Test262.AssignmentGlobal.Program.Written.own
#print axioms JsProof.Test262.AssignmentGlobal.Program.Written.executed
#print axioms JsProof.Test262.AssignmentGlobal.observe_iff
#print axioms JsProof.Test262.AssignmentGlobal.created_descriptor
#print axioms JsProof.Test262.AssignmentGlobal.field_values
#print axioms JsProof.Test262.AssignmentGlobal.run_iff
#print axioms JsProof.Test262.AssignmentGlobal.check_iff
#print axioms JsProof.Test262.AssignmentGlobal.Passed.unique
#print axioms JsProof.Test262.AssignmentGlobal.pass
#print axioms JsProof.Test262.AssignmentGlobal.no_strict_script

def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any Program.check
  | _ => false

def observed (name prop configurable : String) :=
  "function foo(){" ++ name ++ "=17;}foo();var desc=Object.getOwnPropertyDescriptor(this,'" ++
  prop ++ "');assert.sameValue(desc.value,17);assert.sameValue(desc.writable,true);" ++
  "assert.sameValue(desc.enumerable,true);assert.sameValue(desc.configurable," ++ configurable ++ ");"

theorem existing : accepted "eval=6;" = true := by kernel_rfl
theorem implicit : accepted "arguments=5;" = true := by kernel_rfl
theorem keyword : accepted "yield=7;" = true := by kernel_rfl
theorem created : accepted (observed "__freshNew__" "__freshNew__" "true") = true := by kernel_rfl
theorem old : accepted (observed "foo" "foo" "true") = false := by kernel_rfl
theorem declared : accepted (observed "desc" "desc" "true") = false := by kernel_rfl
theorem local_arguments : accepted (observed "arguments" "arguments" "true") = false := by kernel_rfl
theorem attributes : accepted (observed "xx" "xx" "false") = false := by kernel_rfl
theorem cross_query : accepted (observed "xx" "xy" "true") = false := by kernel_rfl
theorem helper : accepted "assert=3;" = false := by kernel_rfl
theorem immutable : accepted "undefined=3;" = false := by kernel_rfl
theorem directive : accepted "'use strict';eval=1;" = false := by kernel_rfl

theorem eval_preserves :
    (Program.mk "eval" (num 13) none).slot = .data (num 13) true false true := rfl
theorem absent_creates :
    (Program.mk "yield" (num 2) none).slot = .data (num 2) true true true := rfl
end JsProof.Test262.AssignmentGlobal
