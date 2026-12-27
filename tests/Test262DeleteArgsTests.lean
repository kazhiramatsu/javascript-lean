import Test262DeleteArgs
import Test262Reflexivity

/-!
Synthetic deletion probes, including attempts to observe another slot
or to continue a restricted return through a block comment.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.DeleteArgs
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 2300000
set_option exponentiation.threshold 4096
#print axioms JsProof.Test262.DeleteArgs.parse
#print axioms JsProof.Test262.DeleteArgs.Program.both
#print axioms JsProof.Test262.DeleteArgs.Program.sloppy
#print axioms JsProof.Test262.DeleteArgs.member_iff
#print axioms JsProof.Test262.DeleteArgs.link_present
#print axioms JsProof.Test262.DeleteArgs.Member.severed
#print axioms JsProof.Test262.DeleteArgs.remove_iff
#print axioms JsProof.Test262.DeleteArgs.run_iff
#print axioms JsProof.Test262.DeleteArgs.observed_result
#print axioms JsProof.Test262.DeleteArgs.Passed.severed
#print axioms JsProof.Test262.DeleteArgs.check_iff
#print axioms JsProof.Test262.DeleteArgs.Passed.unique
#print axioms JsProof.Test262.DeleteArgs.pass
#print axioms JsProof.Test262.DeleteArgs.passBoth
#print axioms JsProof.Test262.DeleteArgs.passSloppy
#print axioms JsProof.Test262.DeleteArgs.passStrict
def accepted (source : String) (mode : Program → Bool) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any mode
  | _ => false

def direct (ref : String) :=
  "(function(){assert.sameValue(delete " ++ ref ++
  ",false);assert.notSameValue(" ++ ref ++ ",undefined);})();"

def stored (name result value : String) :=
  "(function(){var d=delete " ++ name ++ ";assert.sameValue(d," ++ result ++
  ",'status');assert.sameValue(" ++ name ++ "," ++ value ++ ",'result');})();"

def named (ref again status value after : String) (method : Bool) :=
  "function foo(a,b){// a declaration" ++ "\nvar d=delete " ++ ref ++
    ";return" ++ after ++ "d===" ++ status ++ "&&" ++ again ++ "===" ++ value ++
    ";}assert" ++ (if method then ".sameValue" else "") ++ "(foo(9,5)" ++
    (if method then ",true" else "") ++ ",'done');"

theorem binding : accepted (direct "arguments") Program.sloppy = true := by kernel_rfl
theorem callee : accepted (stored "arguments.callee" "true" "undefined") Program.sloppy =
    true := by kernel_rfl
theorem parameter : accepted (named "b" "b" "false" "5" " " false) Program.sloppy =
    true := by kernel_rfl
theorem index : accepted (named "arguments[1]" "arguments[1]" "true" "undefined" " " true)
    Program.both = true := by kernel_rfl
theorem absent : accepted (named "arguments[8]" "arguments[8]" "true" "undefined" " " true)
    Program.both = true := by kernel_rfl
theorem stale : accepted (named "arguments[0]" "arguments[0]" "true" "9" " " true)
    Program.both = false := by kernel_rfl
theorem disjoint : accepted (named "a" "b" "false" "5" " " false) Program.sloppy =
    false := by kernel_rfl
theorem invalid_return : accepted (named "a" "a" "false" "9" "/*\n*/" false)
    Program.sloppy = false := by kernel_rfl
theorem strict_not_allowed : accepted (direct "arguments") (Program.check true) =
    false := by kernel_rfl
theorem bad_status : accepted (stored "arguments.callee" "false" "undefined")
    Program.sloppy = false := by kernel_rfl
end JsProof.Test262.DeleteArgs
