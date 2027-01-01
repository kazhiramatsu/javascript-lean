import JPreservationBridgeCountdownEvidence
import JPreservationBridgeExamples

/-!
Synthetic regressions for the saved completion, the two eval modes,
repeated names, and changes to the decrement or control path.
-/
namespace JsProof.JSCert.Typed.Invariant.Script.Comparison.Countdown
open Concrete Total Window Control
open JsProof.Test262
open JsProof.Test262.Completions (Scalar Assertion Observation World Completion Event returned)
open JsProof.Test262.Completions.Flow (Statement evaluate Listed driver)
open JsProof.Test262.Runtime (Lexeme)
open Cases
open Switch (Exact)
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st mid post : St} {cx : Ctx} {strict : Bool} {a : Assertion}

def examples :=
  [sample "var j=2; 9; while(j -= 1){}" .undef,
   sample "var j=2; 6; while(j -= 1){11;22;}" (.num 22),
   sample "var j=2; 8; while(j -= 1){23;continue;}" (.num 23)]

theorem expected : Completions.both (driver false) examples = true := by kernel_rfl

theorem selected_all (strict : Bool) : covered strict examples = true := by
  cases strict <;> kernel_rfl

theorem compared (strict : Bool) : examples.map (allAgreement strict) =
    [some false,some true,some true] := by
  cases strict <;> kernel_rfl

theorem wrong_counter :
    allAgreement true (sample "var j=3; 9; while(j -= 1){}" .undef) = none := by kernel_rfl
theorem wrong_test :
    allAgreement false (sample "var j=2; 9; while(j -= 2){}" .undef) = none := by kernel_rfl
theorem wrong_target :
    allAgreement true (sample "var j=2; 9; while(i -= 1){}" .undef) = none := by kernel_rfl
theorem abrupt_body :
    allAgreement true (sample "var j=2; 9; while(j -= 1){break;}" .undef) = none := by kernel_rfl
theorem wrong_answer :
    Completions.both (driver false) [sample "var j=2; 9; while(j -= 1){}" (.num 9)] = false :=
  by kernel_rfl

theorem checked_history
    (bridge : Projects (Execution.Derives (configuration cfg strict examples))) :
    ∃ os t last, Completions.Sequence (driver false) strict {} examples os t ∧
      History (configuration cfg strict examples) strict F.state_initial_0 {} examples os t last ∧
      Each (configuration cfg strict examples) strict F.state_initial_0 examples os last := by
  obtain ⟨os,t,run⟩ := checked strict expected
  obtain ⟨last,all⟩ := history bridge (Ready.initial strict) run (configured cfg strict examples)
    (selected_all strict)
  exact ⟨os,t,last,run,all,all.each⟩

end JsProof.JSCert.Typed.Invariant.Script.Comparison.Countdown
