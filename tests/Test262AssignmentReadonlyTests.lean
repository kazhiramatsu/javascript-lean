import Test262AssignmentReadonly
import Test262Reflexivity

/-!
Read-only controls that distinguish strictness, receiver and result.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AssignmentReadonly
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 2100000
set_option exponentiation.threshold 4096
#print axioms JsProof.Test262.AssignmentReadonly.lexAll
#print axioms JsProof.Test262.AssignmentReadonly.parse
#print axioms JsProof.Test262.AssignmentReadonly.Program.check
#print axioms JsProof.Test262.AssignmentReadonly.locked_iff
#print axioms JsProof.Test262.AssignmentReadonly.Frame.Locked.get
#print axioms JsProof.Test262.AssignmentReadonly.Frame.Locked.failed
#print axioms JsProof.Test262.AssignmentReadonly.Frame.Locked.unchanged
#print axioms JsProof.Test262.AssignmentReadonly.Frame.Locked.inherited
#print axioms JsProof.Test262.AssignmentReadonly.Frame.Locked.readback
#print axioms JsProof.Test262.AssignmentReadonly.check_iff
#print axioms JsProof.Test262.AssignmentReadonly.Passed.after_inherited
#print axioms JsProof.Test262.AssignmentReadonly.pass
#print axioms JsProof.Test262.AssignmentReadonly.exclusive_mode

def accepted (strict : Bool) (body : String) : Bool :=
  match lexAll body with
  | .ok ts => (parse ts).any (Program.check strict)
  | _ => false

def attempted (site : String) :=
  "assert.throws(TypeError,function(){" ++ site ++ "=6;});"

def inherited (middle own : String) :=
  "function foo(){};Object.defineProperty(foo.prototype,'bar',{value:14});" ++
  "var o=new foo();" ++ middle ++ "assert.sameValue(o.bar," ++ own ++ ");"

def failed := inherited (attempted "o.bar") "14"
def silent (own : String) :=
  inherited ("o.bar=20;assert.sameValue(o.hasOwnProperty('bar')," ++ own ++ ");") "14"

theorem strict_pi : accepted true (attempted "Math.PI") = true := by kernel_rfl
theorem wrong_pi : accepted false (attempted "Math.PI") = false := by kernel_rfl
theorem arity : accepted true (attempted "Function.length") = true := by kernel_rfl
theorem infinity :
    accepted true ("var global=this;" ++ attempted "global.Infinity") = true := by kernel_rfl
theorem not_bound : accepted true (attempted "global.undefined") = false := by kernel_rfl
theorem unsupported : accepted true (attempted "Math.Ordinary") = false := by kernel_rfl
theorem ancestor_failure : accepted true failed = true := by kernel_rfl
theorem ancestor_wrong : accepted false failed = false := by kernel_rfl
theorem ancestor_refused : accepted false (silent "false") = true := by kernel_rfl
theorem ancestor_new : accepted false (silent "true") = false := by kernel_rfl
theorem ancestor_strict : accepted true (silent "false") = false := by kernel_rfl
theorem wrong_written : accepted true (inherited (attempted "o.bar") "6") = false := by kernel_rfl
theorem saved : accepted false ("var __e=Math.E;Math.E=4;if(Math.E!==__e){" ++
    "throw new Test262Error('modified'+(Math.E));}") = true := by kernel_rfl
end JsProof.Test262.AssignmentReadonly
