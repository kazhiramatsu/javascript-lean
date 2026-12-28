import Test262BlockMissing
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.BlockMissing.Tests

def accepts (src : String) : Bool :=
  match lex src with
  | .ok ts => match parse ts with
    | some p => check p
    | none => false
  | .error _ => false


def attempt (n subj op : String) :=
  "var caught=false;try{{let xx=7;throw 11;}}catch(e){caught=true;"
  ++ "assert.sameValue(e," ++ n ++ ");(function(){try{assert.sameValue("
  ++ subj ++ ",undefined);eval('xx');assert(false);}catch(e2){assert(e2 instanceof "
  ++ op ++ ");}})();}assert(caught);"

theorem unresolved :
    accepts (attempt "11" "xx" "ReferenceError") = true := by kernel_rfl

theorem badComparison :
    accepts (attempt "8" "xx" "ReferenceError") = false := by kernel_rfl

theorem reachableArgument :
    accepts (attempt "11" "e" "ReferenceError") = false := by kernel_rfl

theorem differentClass :
    accepts (attempt "11" "xx" "TypeError") = false := by kernel_rfl

theorem extra :
    accepts (attempt "11" "xx" "ReferenceError" ++ "eval('xx');") = false := by kernel_rfl


end JsProof.Test262.BlockMissing.Tests

#print axioms JsProof.Test262.BlockMissing.Frame
#print axioms JsProof.Test262.BlockMissing.Finish
#print axioms JsProof.Test262.BlockMissing.Tail
#print axioms JsProof.Test262.BlockMissing.firstArgument
#print axioms JsProof.Test262.BlockMissing.missing_aborts
#print axioms JsProof.Test262.BlockMissing.Instance
#print axioms JsProof.Test262.BlockMissing.Program
#print axioms JsProof.Test262.BlockMissing.pending
#print axioms JsProof.Test262.BlockMissing.announce
#print axioms JsProof.Test262.BlockMissing.declare
#print axioms JsProof.Test262.BlockMissing.flag_updates
#print axioms JsProof.Test262.BlockMissing.enter
#print axioms JsProof.Test262.BlockMissing.protectedBlock
#print axioms JsProof.Test262.BlockMissing.escaped
#print axioms JsProof.Test262.BlockMissing.probe
#print axioms JsProof.Test262.BlockMissing.block_exit
#print axioms JsProof.Test262.BlockMissing.first_catch
#print axioms JsProof.Test262.BlockMissing.checked
#print axioms JsProof.Test262.BlockMissing.first_check
#print axioms JsProof.Test262.BlockMissing.errorAt
#print axioms JsProof.Test262.BlockMissing.missing
#print axioms JsProof.Test262.BlockMissing.lex
#print axioms JsProof.Test262.BlockMissing.Read.script
#print axioms JsProof.Test262.BlockMissing.parse
#print axioms JsProof.Test262.BlockMissing.parse_iff
#print axioms JsProof.Test262.BlockMissing.finalState
#print axioms JsProof.Test262.BlockMissing.Trace
#print axioms JsProof.Test262.BlockMissing.check
#print axioms JsProof.Test262.BlockMissing.check_iff
#print axioms JsProof.Test262.BlockMissing.Pass
#print axioms JsProof.Test262.BlockMissing.pass_both
#print axioms JsProof.Test262.BlockMissing.replay
#print axioms JsProof.Test262.BlockMissing.Pass.effects
#print axioms JsProof.Test262.BlockMissing.Tests.unresolved
#print axioms JsProof.Test262.BlockMissing.Tests.badComparison
#print axioms JsProof.Test262.BlockMissing.Tests.reachableArgument
#print axioms JsProof.Test262.BlockMissing.Tests.differentClass
#print axioms JsProof.Test262.BlockMissing.Tests.extra
