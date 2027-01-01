import JPreservationBridgeMutableEvidence
import JPreservationBridgeExamples

/-! Synthetic cases, including repeated variable names, both declaration
    positions, changed completion values and rejected update syntax. -/
namespace JsProof.JSCert.Typed.Invariant.Script.Comparison.Mutable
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

open Total.Heap
open Local (Parsed FreshEval strictRoot inEval singleArg callEval configure)
variable {base : St} {caller : Ctx} {n : Nat} {src : E .t_string} {file : Prog}
  {out : Out} {p : Counter}

def examples :=
  [sample "9;for(var j=false;j;){17;}" .undef,
   sample "6;for(var j=true;j;j=false){11;22;}" (.num 22),
   sample "var j;8;for(j=true;j;j=false){}" .undef,
   sample "var j;88;for(j=true;j;j=false){23;continue;}" (.num 23)]

theorem expected : Completions.both (driver false) examples = true := by kernel_rfl
theorem selected_all : covered true examples = true := by kernel_rfl
theorem compared : examples.map (allAgreement true) =
    [some false,some true,some false,some true] := by kernel_rfl

theorem reject_sloppy : covered false examples = false := by kernel_rfl
theorem reject_changed_test :
    allAgreement true (sample "8;for(var j=true;true;j=false){}" .undef) = none := by kernel_rfl
theorem reject_wrong_variable :
    allAgreement true (sample "8;for(var j=true;j;a=false){}" .undef) = none := by kernel_rfl
theorem reject_skipped_update :
    allAgreement true (sample "8;for(var j=true;j;){}" .undef) = none := by kernel_rfl
theorem reject_script_variable :
    allAgreement true (sample "8;for(j=true;j;j=false){}" .undef) = none := by kernel_rfl
theorem reject_extra_statement :
    allAgreement true (sample "8;for(var j=false;j;){}4;" (.num 4)) = none := by kernel_rfl

theorem checked_history (bridge : Projects (Execution.Derives (configuration cfg examples))) :
    ∃ os t last, Completions.Sequence (driver false) true {} examples os t ∧
      History (configuration cfg examples) (Global.entry true) strictRoot {} examples os t last ∧
      FreshEval last (Global.entry true) 5 ∧
      Each (configuration cfg examples) (Global.entry true) 1 examples os last := by
  have ok := expected
  rw [Completions.both,Bool.and_eq_true] at ok
  obtain ⟨os,t,run⟩ := Completions.checked.mp ok.2
  obtain ⟨last,all⟩ := history bridge strictRoot (Local.root_mode true)
    run (configured cfg examples) selected_all
  exact ⟨os,t,last,run,all,all.frame.2.1,all.each⟩

end JsProof.JSCert.Typed.Invariant.Script.Comparison.Mutable
