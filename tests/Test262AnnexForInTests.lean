import Test262AnnexForIn
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.AnnexForIn.Tests

def accepted (src : String) : Bool :=
  match lex src with
  | .ok ts => match parse ts with
    | some task => check task
    | none => false
  | .error _ => false

def trialCode (lhs n : String) :=
  "(function(){var effects=0;var stored;for(var a=" ++ lhs ++
  " in stored=a,{a:0,b:1,c:2});assert.sameValue(stored," ++ n ++
  ");assert.sameValue(effects,1,'only once');})();"

def counted (n : String) :=
  "(function(){var iterations=0;for(var a=0 in {a:0,b:1,c:2}){++iterations;}" ++
  "assert.sameValue(iterations," ++ n ++ ");})();"

theorem right_after_increment : accepted (trialCode "++effects" "1") = true := by kernel_rfl
theorem sequence : accepted (trialCode "(++effects,-1)" "-1" ++ counted "3") = true :=
  by kernel_rfl

theorem early : accepted (trialCode "(++effects,-1)" "0") = false := by kernel_rfl
theorem undefined_effect : accepted (trialCode "++other" "1") = false := by kernel_rfl
theorem missing_prefix : accepted (trialCode "0" "0") = false := by kernel_rfl
theorem wrong_visits : accepted (counted "2") = false := by kernel_rfl
theorem extra : accepted (counted "3" ++ "var unexpected;") = false := by kernel_rfl
theorem strict_banned (text : String) : ¬Pass true text := no_strict text
theorem negative_zero :
    accepted "(function(){for(var a=0 in {});assert.sameValue(a,-0);})();" = false :=
  by kernel_rfl
theorem malformed :
    accepted "(function(){for(var a=0 in {});assert.sameValue(a,0);})();x" = false :=
  by kernel_rfl

end JsProof.Test262.AnnexForIn.Tests

#print axioms JsProof.Test262.AnnexForIn.V
#print axioms JsProof.Test262.AnnexForIn.Seed
#print axioms JsProof.Test262.AnnexForIn.Locals
#print axioms JsProof.Test262.AnnexForIn.Form
#print axioms JsProof.Test262.AnnexForIn.negative
#print axioms JsProof.Test262.AnnexForIn.evaluate
#print axioms JsProof.Test262.AnnexForIn.put
#print axioms JsProof.Test262.AnnexForIn.object
#print axioms JsProof.Test262.AnnexForIn.rhs
#print axioms JsProof.Test262.AnnexForIn.prepare
#print axioms JsProof.Test262.AnnexForIn.Head
#print axioms JsProof.Test262.AnnexForIn.prepare_iff
#print axioms JsProof.Test262.AnnexForIn.seeded
#print axioms JsProof.Test262.AnnexForIn.writes
#print axioms JsProof.Test262.AnnexForIn.prepared
#print axioms JsProof.Test262.AnnexForIn.increment_exact
#print axioms JsProof.Test262.AnnexForIn.next
#print axioms JsProof.Test262.AnnexForIn.step
#print axioms JsProof.Test262.AnnexForIn.rebound
#print axioms JsProof.Test262.AnnexForIn.Preserved
#print axioms JsProof.Test262.AnnexForIn.preserve
#print axioms JsProof.Test262.AnnexForIn.enumerate
#print axioms JsProof.Test262.AnnexForIn.Result
#print axioms JsProof.Test262.AnnexForIn.finished
#print axioms JsProof.Test262.AnnexForIn.names
#print axioms JsProof.Test262.AnnexForIn.lastHeap
#print axioms JsProof.Test262.AnnexForIn.covered
#print axioms JsProof.Test262.AnnexForIn.exact_result
#print axioms JsProof.Test262.AnnexForIn.result_iff
#print axioms JsProof.Test262.AnnexForIn.empty_retains
#print axioms JsProof.Test262.AnnexForIn.iteration_count
#print axioms JsProof.Test262.AnnexForIn.Slot
#print axioms JsProof.Test262.AnnexForIn.Probe
#print axioms JsProof.Test262.AnnexForIn.read
#print axioms JsProof.Test262.AnnexForIn.holds
#print axioms JsProof.Test262.AnnexForIn.asserting
#print axioms JsProof.Test262.AnnexForIn.asserting_iff
#print axioms JsProof.Test262.AnnexForIn.Trial
#print axioms JsProof.Test262.AnnexForIn.Program
#print axioms JsProof.Test262.AnnexForIn.test
#print axioms JsProof.Test262.AnnexForIn.Passed
#print axioms JsProof.Test262.AnnexForIn.test_iff
#print axioms JsProof.Test262.AnnexForIn.check
#print axioms JsProof.Test262.AnnexForIn.Observed
#print axioms JsProof.Test262.AnnexForIn.check_iff
#print axioms JsProof.Test262.AnnexForIn.Reader
#print axioms JsProof.Test262.AnnexForIn.optional
#print axioms JsProof.Test262.AnnexForIn.seed
#print axioms JsProof.Test262.AnnexForIn.head
#print axioms JsProof.Test262.AnnexForIn.argument
#print axioms JsProof.Test262.AnnexForIn.assertion
#print axioms JsProof.Test262.AnnexForIn.more
#print axioms JsProof.Test262.AnnexForIn.trial
#print axioms JsProof.Test262.AnnexForIn.series
#print axioms JsProof.Test262.AnnexForIn.parse
#print axioms JsProof.Test262.AnnexForIn.lex
#print axioms JsProof.Test262.AnnexForIn.Pass
#print axioms JsProof.Test262.AnnexForIn.pass_sloppy
#print axioms JsProof.Test262.AnnexForIn.replay
#print axioms JsProof.Test262.AnnexForIn.no_strict
#print axioms JsProof.Test262.AnnexForIn.Tests.right_after_increment
#print axioms JsProof.Test262.AnnexForIn.Tests.sequence
#print axioms JsProof.Test262.AnnexForIn.Tests.early
#print axioms JsProof.Test262.AnnexForIn.Tests.undefined_effect
#print axioms JsProof.Test262.AnnexForIn.Tests.missing_prefix
#print axioms JsProof.Test262.AnnexForIn.Tests.wrong_visits
#print axioms JsProof.Test262.AnnexForIn.Tests.extra
#print axioms JsProof.Test262.AnnexForIn.Tests.strict_banned
#print axioms JsProof.Test262.AnnexForIn.Tests.negative_zero
#print axioms JsProof.Test262.AnnexForIn.Tests.malformed
