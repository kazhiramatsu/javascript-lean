import Test262UpdateEnvCounter
import Test262Reflexivity

/-!
Synthetic scripts cover counter order, directives and distinct owners.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.UpdateEnv
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.UpdateEnv.lexAll
#print axioms JsProof.Test262.UpdateEnv.parse
#print axioms JsProof.Test262.UpdateEnv.Program.check
#print axioms JsProof.Test262.UpdateEnv.Native.trimmed_front
#print axioms JsProof.Test262.UpdateEnv.Native.trimmed
#print axioms JsProof.Test262.UpdateEnv.Native.scanned
#print axioms JsProof.Test262.UpdateEnv.Native.signed
#print axioms JsProof.Test262.UpdateEnv.Native.nonempty
#print axioms JsProof.Test262.UpdateEnv.Native.invalid_integer
#print axioms JsProof.Test262.UpdateEnv.Native.invalid_power
#print axioms JsProof.Test262.UpdateEnv.Native.same_text
#print axioms JsProof.Test262.UpdateEnv.Native.different
#print axioms JsProof.Test262.UpdateEnv.Native.fraction_mem
#print axioms JsProof.Test262.UpdateEnv.Native.bad_finish
#print axioms JsProof.Test262.UpdateEnv.Native.invalid_decimal
#print axioms JsProof.Test262.UpdateEnv.Native.invalid_zero
#print axioms JsProof.Test262.UpdateEnv.Native.invalid
#print axioms JsProof.Test262.UpdateEnv.Native.malformed
#print axioms JsProof.Test262.UpdateEnv.Native.keyword
#print axioms JsProof.Test262.UpdateEnv.Builtin.text_primitive
#print axioms JsProof.Test262.UpdateEnv.Builtin.convert
#print axioms JsProof.Test262.UpdateEnv.Builtin.no_eval
#print axioms JsProof.Test262.UpdateEnv.Builtin.any_native
#print axioms JsProof.Test262.UpdateEnv.Builtin.example_ok
#print axioms JsProof.Test262.UpdateEnv.Builtin.retained
#print axioms JsProof.Test262.UpdateEnv.ready_iff
#print axioms JsProof.Test262.UpdateEnv.Plan.Ready.written
#print axioms JsProof.Test262.UpdateEnv.Plan.Ready.thrown
#print axioms JsProof.Test262.UpdateEnv.deleted_iff
#print axioms JsProof.Test262.UpdateEnv.compare_same
#print axioms JsProof.Test262.UpdateEnv.recreate_iff
#print axioms JsProof.Test262.UpdateEnv.CreatePlan.Passed.recreated
#print axioms JsProof.Test262.UpdateEnv.Deleted.gone
#print axioms JsProof.Test262.UpdateEnv.strict_iff
#print axioms JsProof.Test262.UpdateEnv.Deleted.Passed.at_write
#print axioms JsProof.Test262.UpdateEnv.skipped
#print axioms JsProof.Test262.UpdateEnv.run_iff
#print axioms JsProof.Test262.UpdateEnv.check_iff
#print axioms JsProof.Test262.UpdateEnv.Passed.unique
#print axioms JsProof.Test262.UpdateEnv.pass
#print axioms JsProof.Test262.UpdateEnv.no_strict_script
#print axioms JsProof.Test262.UpdateEnv.increment_executes
#print axioms JsProof.Test262.UpdateEnv.Deleted.Passed.counter
def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any Program.check
  | _ => false

def deleting := "var scope={ get x(){ delete this.x; return -2; } };"
def loose (op extra : String) := "var x=5;" ++ deleting ++ "with(scope){" ++ op ++ ";}"
    ++ "if(scope.x!==" ++ extra ++ "){throw new Test262Error('inner'+(scope.x));}"
    ++ "if(x!==5){throw new Test262Error('outer'+(x));}"

theorem pre : accepted (loose "++x" "-1") = true := by kernel_rfl
theorem after : accepted (loose "x--" "-3") = true := by kernel_rfl
theorem wrong_result : accepted (loose "x--" "-2") = false := by kernel_rfl
theorem line : accepted (loose "x\n++" "-1") = false := by kernel_rfl

def checked (marker expected : String) :=
  "var count=3;" ++ deleting ++ "with(scope){(function(){'" ++ marker ++ "';"
    ++ "assert.throws(ReferenceError,()=>{count++; --x; count++;}); count++;})();}"
    ++ "assert.sameValue(count," ++ expected ++ "); assert(!('x' in scope));"
theorem counted : accepted (checked "use strict" "5") = true := by kernel_rfl
theorem escaped : accepted (checked "use\\x20strict" "5") = false := by kernel_rfl
theorem after_throw : accepted (checked "use strict" "6") = false := by kernel_rfl

theorem builtin : accepted "eval /*same line*/ ++;" = true := by kernel_rfl
theorem builtin_prefix : accepted "--\neval;" = true := by kernel_rfl
theorem arguments_dead : accepted
    "if(false){ arguments /*same*/ --; }" = true := by kernel_rfl
theorem arguments_active : accepted
    "if(true){ arguments--; }" = false := by kernel_rfl
theorem restricted : accepted "'use strict';eval++;" = false := by kernel_rfl
theorem eval_call : accepted "eval('x')++;" = false := by kernel_rfl

end JsProof.Test262.UpdateEnv
