import JPreservationBridgeFragments
import JPreservationBridgeExamples

/-! Synthetic scripts include both completion-slot cases and an unreachable suffix. -/
namespace JsProof.JSCert.Typed.Invariant.Script.Comparison
open Concrete Total Window Control
open JsProof.Test262
open JsProof.Test262.Completions (Scalar)
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op

open JsProof.Test262.Completions.Flow (Statement)
open JsProof.Test262.Runtime (Lexeme)

open JsProof.Test262.Completions (Assertion Observation World)
open JsProof.Test262.Completions.Flow (driver)

variable {cfg : Input} {strict : Bool} {prior : Constant} {p : Construct}
    {a : Assertion} {obs : Observation} {w t : World}
    {tests : List Assertion} {events : List Observation} {source : String}


def soloChoices :=
  [sample "if(9);" .undef,sample "test262id:27;" (.num 27),
   sample "test262id:{18;21;break test262id;19;}" (.num 21),
   sample "test262id:{break test262id;9;}" .undef]

theorem solo_choices_checked : Completions.both (driver false) soloChoices = true := by kernel_rfl

theorem solo_choices_compared (mode : Bool) : combined.covered mode soloChoices = true := by
  cases mode <;> kernel_rfl

theorem solo_while : allAgreement false (sample "while(false){2;}" .undef) =
    some true := by kernel_rfl

theorem solo_while_prior : allAgreement true (sample "8;while(false){2;}" .undef) =
    some false := by kernel_rfl

theorem solo_finally : allAgreement true
    (sample "try{throw 11;}catch(e){}finally{9;}" .undef) = some true := by kernel_rfl

theorem solo_bad_target : allAgreement false
    (sample "test262id:{break outer;}" .undef) = none := by kernel_rfl

theorem solo_break_line : allAgreement false
    (sample "test262id:{break\ntest262id;}" .undef) = none := by kernel_rfl

theorem solo_wrong_tail : allAgreement true
    (sample "test262id:{break test262id;42;} 13;" .undef) = none := by kernel_rfl

theorem solo_extra_else : allAgreement true
    (sample "if(8);else;" .undef) = none := by kernel_rfl

def slotDemo := sample "if(9);" .undef

theorem slot_demo_read (mode : Bool) :
    soloTranslate mode slotDemo.text = some (.emptyIf (.number 9)) := by
  cases mode <;> kernel_rfl

theorem slot_demo_checked : Completions.both (driver false) [slotDemo] = true := by kernel_rfl

theorem distinct_slots (bridge : Projects (Execution.Derives cfg)) (strict : Bool) :
    ∃ obs target file o, Completions.Step (driver false) strict {} slotDemo obs target ∧
      SoloPairing cfg strict slotDemo obs (.emptyIf (.number 9)) file o ∧
      o.val.atN 1 ≠ encode obs.raw ∧ observe (o.val.atN 1) = scalar obs.actual := by
  have h : Completions.check (driver false) strict [slotDemo] = true := by
    have ok := slot_demo_checked
    rw [Completions.both,Bool.and_eq_true] at ok
    cases strict
    · exact ok.1
    · exact ok.2
  obtain ⟨os,u,run⟩ := Completions.checked.mp h
  cases run with
  | more step _ =>
    obtain ⟨file,o,rel⟩ := solo_paired bridge step (solo_translated (slot_demo_read strict))
    refine ⟨_,_,file,o,step,rel,fun same => ?_,?_⟩
    · cases rel.internal.mp same
    · rw [rel.actual]
      exact rel.agreement

end JsProof.JSCert.Typed.Invariant.Script.Comparison
