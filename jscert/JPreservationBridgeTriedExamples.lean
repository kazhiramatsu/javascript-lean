import JPreservationBridgeTriedEvidence
import JPreservationBridgeExamples

/-!
Synthetic regressions for the saved completion, the two eval modes,
repeated names, and changes to the update, the binder and the answer.
-/
namespace JsProof.JSCert.Typed.Invariant.Script.Comparison.Tried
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

def stored (text : String) (expected : Scalar := .undef) : Assertion :=
  {(sample text expected) with sink := .named "completion"}

def examples :=
  [stored "for(var j=0;j<2;++j){if(j){try{throw 1;}catch(e){break;}}9;}",
   stored "for(var j=0;j<2;++j){if(j){try{}finally{continue;}}8;}",
   stored "for(var j=0;j<2;++j){if(j){try{throw 6;}catch(e){}finally{break;}}7;}"]

theorem expected : Completions.both (driver false) examples = true := by kernel_rfl

theorem compared (strict : Bool) : examples.map (allAgreement strict) =
    [some false,some false,some false] := by
  cases strict <;> kernel_rfl

theorem selected_all (strict : Bool) : covered strict examples = true := by
  have h := congrArg (fun ys => ys.all Option.isSome) (compared strict)
  rw [List.all_map] at h
  exact h

theorem different_binder :
    allAgreement true
      (stored "for(var j=0;j<2;++j){if(j){try{throw 1;}catch(err){break;}}9;}") = none := by
  kernel_rfl

theorem wrong_target :
    allAgreement false
      (stored "for(var j=0;j<2;++i){if(j){try{}finally{break;}}8;}") = none := by
  kernel_rfl

theorem wrong_answer :
    Completions.both (driver false)
      [stored "for(var j=0;j<2;++j){if(j){try{}finally{continue;}}8;}" (.num 8)] = false :=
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

end JsProof.JSCert.Typed.Invariant.Script.Comparison.Tried
