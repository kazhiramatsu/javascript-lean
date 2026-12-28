import Test262TryDelete
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.TryDelete.Tests

def accepted (src : String) : Bool :=
  match lex src with
  | .ok ts => match parse ts with
    | some task => check task
    | none => false
  | .error _ => false



def fixture (x op finalName : String) :=
  "try{throw 'a';throw new Test262Error('unused');}catch(e){if(delete " ++ op ++
  "){throw new Test262Error('lost');}if(e!=='" ++ x ++ "'){throw new Test262Error('wrong'+e);}}" ++
  "try{throw 'b';throw new Test262Error('bad');}catch(e){}try{" ++ finalName ++
  ";throw new Test262Error('retained');}catch(err){}"

theorem deny : accepted (fixture "a" "e" "e") = true := by kernel_rfl
theorem wrong : accepted (fixture "z" "e" "e") = false := by kernel_rfl
theorem wrongKey : accepted (fixture "a" "err" "e") = false := by kernel_rfl
theorem wrongFinal : accepted (fixture "a" "e" "err") = false := by kernel_rfl
theorem suffix : accepted (fixture "a" "e" "e" ++ "e=3;") = false := by kernel_rfl
theorem strict : ¬Pass true src := no_strict src


end JsProof.Test262.TryDelete.Tests

#print axioms JsProof.Test262.TryDelete.binding
#print axioms JsProof.Test262.TryDelete.hooks
#print axioms JsProof.Test262.TryDelete.erase
#print axioms JsProof.Test262.TryDelete.erase_iff
#print axioms JsProof.Test262.TryDelete.bound
#print axioms JsProof.Test262.TryDelete.kept
#print axioms JsProof.Test262.TryDelete.unresolved
#print axioms JsProof.Test262.TryDelete.Program
#print axioms JsProof.Test262.TryDelete.str
#print axioms JsProof.Test262.TryDelete.failNow
#print axioms JsProof.Test262.TryDelete.rejectFallthrough
#print axioms JsProof.Test262.TryDelete.unreachable
#print axioms JsProof.Test262.TryDelete.inspect
#print axioms JsProof.Test262.TryDelete.denial
#print axioms JsProof.Test262.TryDelete.initial
#print axioms JsProof.Test262.TryDelete.send
#print axioms JsProof.Test262.TryDelete.missing
#print axioms JsProof.Test262.TryDelete.discard
#print axioms JsProof.Test262.TryDelete.run
#print axioms JsProof.Test262.TryDelete.first_step
#print axioms JsProof.Test262.TryDelete.absent
#print axioms JsProof.Test262.TryDelete.Observed
#print axioms JsProof.Test262.TryDelete.check
#print axioms JsProof.Test262.TryDelete.check_iff
#print axioms JsProof.Test262.TryDelete.lex
#print axioms JsProof.Test262.TryDelete.protectedThrow
#print axioms JsProof.Test262.TryDelete.parse
#print axioms JsProof.Test262.TryDelete.Pass
#print axioms JsProof.Test262.TryDelete.pass_sloppy
#print axioms JsProof.Test262.TryDelete.replay
#print axioms JsProof.Test262.TryDelete.no_strict
#print axioms JsProof.Test262.TryDelete.Tests.deny
#print axioms JsProof.Test262.TryDelete.Tests.wrong
#print axioms JsProof.Test262.TryDelete.Tests.wrongKey
#print axioms JsProof.Test262.TryDelete.Tests.wrongFinal
#print axioms JsProof.Test262.TryDelete.Tests.suffix
#print axioms JsProof.Test262.TryDelete.Tests.strict
