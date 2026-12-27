import Test262AssignmentDeleted
import Test262Reflexivity

/-!
Strict inner closures and the two enclosing Script placements.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AssignmentDeleted
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 1800000
#print axioms JsProof.Test262.AssignmentDeleted.lexAll
#print axioms JsProof.Test262.AssignmentDeleted.parse
#print axioms JsProof.Test262.AssignmentDeleted.Program.check
#print axioms JsProof.Test262.AssignmentDeleted.remove_iff
#print axioms JsProof.Test262.AssignmentDeleted.erase_iff
#print axioms JsProof.Test262.AssignmentDeleted.Program.Erased.at_write
#print axioms JsProof.Test262.AssignmentDeleted.run_iff
#print axioms JsProof.Test262.AssignmentDeleted.check_iff
#print axioms JsProof.Test262.AssignmentDeleted.Passed.unique
#print axioms JsProof.Test262.AssignmentDeleted.pass
#print axioms JsProof.Test262.AssignmentDeleted.no_strict_script

def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any Program.check
  | _ => false

def arrow (directive kind name : String) :=
  "(function(){'" ++ directive ++ "';assert.throws(" ++ kind ++ ",()=>{" ++
  "count++;x=(delete " ++ name ++ ".x,17);count++;});count++;})();"
def top (seen : String) :=
  "var count=6;var global=this;Object.defineProperty(this,'x',{configurable:true,value:8});" ++
  arrow "use strict" "ReferenceError" "global" ++
  "assert.sameValue(count," ++ seen ++ ");assert(!('x' in this));assert(!('x' in global));"
def nested (body : String) :=
  "var count=6;var scope={x:9};with(scope){" ++ body ++
  "}assert.sameValue(count,8);assert(!('x' in scope));"

theorem inherited_strict :
    accepted (nested (arrow "use strict" "ReferenceError" "scope")) = true := by kernel_rfl
theorem top_level : accepted (top "8") = true := by kernel_rfl
theorem skip_missing : accepted (top "9") = false := by kernel_rfl
theorem wrong_kind : accepted (nested (arrow "use strict" "TypeError" "scope")) = false := by kernel_rfl
theorem rejected_escape :
    accepted (nested (arrow "use\\x20strict" "ReferenceError" "scope")) = false := by kernel_rfl
theorem wrong_target :
    accepted (nested (arrow "use strict" "ReferenceError" "global")) = false := by kernel_rfl
theorem outer_strict :
    accepted ("'use strict';" ++ top "8") = false := by kernel_rfl
end JsProof.Test262.AssignmentDeleted
