import JPreservationBridgePostTrace
import JPreservationBridgeSoloExamples

/-! Synthetic regressions. An earlier value can originate either
    inside or outside the loop. A trailing statement is not reached. -/
namespace JsProof.JSCert.Typed.Invariant.Script.Comparison.Posted
open Concrete Total Window Control
open JsProof.Test262
open JsProof.Test262.Completions (Scalar)
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op

open JsProof.Test262.Completions.Flow (Statement)
open JsProof.Test262.Runtime (Lexeme)
open Total.Heap
open JsProof.Test262.Completions.Flow (evaluate Listed)
open JsProof.Test262.Completions (Assertion Observation World)

open JsProof.Test262.Completions (Completion Exit Event returned)
open JsProof.Test262.Completions.Flow (driver)
open Series (Plan)
variable {cfg : Input} {st : St} {cx : Ctx}

def probes :=
  [sample "90;do{}while(false)" .undef,
   sample "47;do{32;break;33;}while(false);" (.num 32),
   sample "90;do{32;if(true){break;}33;}while(false)" .undef,
   sample "90;do{32;if(true){41;continue;}33;}while(false)" (.num 41),
   sample "do{if(false){83;}else{continue;}}while(false);" .undef,
   sample "90;do{if(true){continue;}else{46;}}while(false)" .undef]

theorem probes_run : Completions.both (driver false) probes = true := by kernel_rfl

theorem probes_agree (mode : Bool) :
    probes.map (allAgreement mode) =
      [some false,some true,some false,some true,some true,some false] := by
  cases mode <;> kernel_rfl

theorem continuous : allAgreement false
    (sample "21;27;do{51;57;continue;}while(false)" (.num 57)) = some true := by kernel_rfl

theorem no_test : (translate true (sample "do{break;}while(false);" .undef).text).map
    (fun p => p.body.done) = some [] := by kernel_rfl

theorem resume_test : (translate false (sample "do{continue;}while(false)" .undef).text).map
    (fun p => p.body.done) = some [.test false] := by kernel_rfl

theorem bad_condition :
    allAgreement false (sample "22;do{break;}while(true)" .undef) = none := by kernel_rfl

theorem bad_label :
    allAgreement true (sample "do{continue outer;}while(false)" .undef) = none := by kernel_rfl

theorem bad_unreached :
    allAgreement false (sample "do{break;throw 72;}while(false)" .undef) = none := by kernel_rfl

theorem omitted_braces :
    allAgreement true (sample "do break;while(false)" .undef) = none := by kernel_rfl

theorem longer_script :
    allAgreement false (sample "do{}while(false);41;" (.num 41)) = none := by kernel_rfl

end JsProof.JSCert.Typed.Invariant.Script.Comparison.Posted
