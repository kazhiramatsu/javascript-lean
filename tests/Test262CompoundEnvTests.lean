import Test262CompoundEnvFresh
import Test262Reflexivity

/-!
Controls distinguish creation from redirection, strict disappearance
from early failure, and resolution after non-strict eval.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.CompoundEnv
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option maxHeartbeats 2000000
set_option Elab.async false

#print axioms JsProof.Objects.Compound.Env.resolve
#print axioms JsProof.Objects.Compound.Env.read
#print axioms JsProof.Objects.Compound.Env.write
#print axioms JsProof.Objects.Compound.Env.resolve_iff
#print axioms JsProof.Objects.Compound.Env.retained
#print axioms JsProof.Objects.Compound.Env.strict_deleted
#print axioms JsProof.Objects.Compound.Env.sloppy_deleted
#print axioms JsProof.Objects.Compound.Env.binary_owner
#print axioms JsProof.Test262.CompoundEnv.lexAll
#print axioms JsProof.Test262.CompoundEnv.parse
#print axioms JsProof.Test262.CompoundEnv.Read.inner
#print axioms JsProof.Test262.CompoundEnv.Program.check
#print axioms JsProof.Test262.CompoundEnv.deleteGetter
#print axioms JsProof.Test262.CompoundEnv.evalRhs
#print axioms JsProof.Test262.CompoundEnv.ready_iff
#print axioms JsProof.Test262.CompoundEnv.Plan.Ready.written
#print axioms JsProof.Test262.CompoundEnv.Plan.Ready.thrown
#print axioms JsProof.Test262.CompoundEnv.require_eq
#print axioms JsProof.Test262.CompoundEnv.deleted_iff
#print axioms JsProof.Test262.CompoundEnv.compare_same
#print axioms JsProof.Test262.CompoundEnv.recreate_iff
#print axioms JsProof.Test262.CompoundEnv.CreatePlan.Passed.recreated
#print axioms JsProof.Test262.CompoundEnv.Deleted.gone
#print axioms JsProof.Test262.CompoundEnv.strict_iff
#print axioms JsProof.Test262.CompoundEnv.Deleted.Passed.at_write
#print axioms JsProof.Test262.CompoundEnv.eval_iff
#print axioms JsProof.Test262.CompoundEnv.returned_inner
#print axioms JsProof.Test262.CompoundEnv.shadow_iff
#print axioms JsProof.Test262.CompoundEnv.Shadow.Passed.distinct
#print axioms JsProof.Test262.CompoundEnv.run_iff
#print axioms JsProof.Test262.CompoundEnv.check_iff
#print axioms JsProof.Test262.CompoundEnv.Passed.unique
#print axioms JsProof.Test262.CompoundEnv.pass
#print axioms JsProof.Test262.CompoundEnv.no_strict_script

def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any Program.check
  | _ => false

def verify (target expected : String) :=
  "if(" ++ target ++ "!==" ++ expected ++ "){throw new Test262Error('mismatch'+(" ++ target ++ "));}"

def getter := "var scope={get x(){delete this.x;return 7;}};"

theorem recreated : accepted ("var x=5;" ++ getter ++ "with(scope){x^=3;}" ++
    verify "scope.x" "4" ++ verify "x" "5") = true := by kernel_rfl

theorem redirected : accepted ("var x=5;" ++ getter ++ "with(scope){x^=3;}" ++
    verify "scope.x" "4" ++ verify "x" "4") = false := by kernel_rfl

def closure (directive : String) :=
  "(function(){'" ++ directive ++ "';assert.throws(ReferenceError,()=>{count++;x+=5;count++;});count++;})();"

def count (name : String) :=
  "assert.sameValue(count,6);assert(!('x' in " ++ name ++ "));"

theorem strict_closure :
    accepted ("var count=4;" ++ getter ++ "with(scope){" ++ closure "use strict" ++ "}" ++
      count "scope") = true := by kernel_rfl

theorem escaped_directive :
    accepted ("var count=4;" ++ getter ++ "with(scope){" ++ closure "use\\x20strict" ++ "}" ++
      count "scope") = false := by kernel_rfl

theorem strict_global :
    accepted ("var count=4;Object.defineProperty(this,'x',{configurable:true,get:function(){delete this.x;return 3;}});" ++
      closure "use strict" ++ count "this") = true := by kernel_rfl

def localEval (code expect : String) :=
  "function testCompoundAssignment(){var x=9;var innerX=(function(){x-=(eval('" ++ code ++
    "'),2);return x;})();" ++ verify "innerX" expect ++ verify "x" "7" ++
    "}testCompoundAssignment();"

theorem shadowed : accepted (localEval "var x=14;" "14") = true := by kernel_rfl
theorem old_binding : accepted (localEval "var x=14;" "7") = false := by kernel_rfl
theorem extra_effect : accepted (localEval "var x=14;x++;" "14") = false := by kernel_rfl
#print axioms JsProof.Test262.CompoundEnv.converted_unchanged
#print axioms JsProof.Test262.CompoundEnv.primitive_unchanged
#print axioms JsProof.Test262.CompoundEnv.Shadow.Passed.values
end JsProof.Test262.CompoundEnv
