import JPreservationBridgeForRead
import JPreservationBridgeExamples

/-! Synthetic checks cover discarded values, preserved values, and
    refusal to silently erase a different header or an unreachable body. -/
namespace JsProof.JSCert.Typed.Invariant.Script.Comparison.Counted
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
open Posted (Jump)
open Statements (Component Grammar Law Linked)
open Switch (Exact)
open JsProof.Test262.Completions.Flow (evaluation_grows)
open Cases

def examples :=
  [sample "18;for(;false;){43;}" .undef,
   sample "for(;true;){64;break;}" (.num 64),
   sample "for(;0;){continue;}" .undef,
   sample "7;for(;true;){break;}" .undef,
   sample "for(;623;){11;73;break;}" (.num 73),
   sample "for(;null;){47;continue;}" .undef]

theorem expected : Completions.both (driver false) examples = true := by kernel_rfl

theorem compared (strict : Bool) :
    examples.map (allAgreement strict) =
      [some false,some true,some true,some false,some true,some true] := by
  cases strict <;> kernel_rfl

theorem tested_once :
    (grammar.translate false
      (sample "4;for(;true;){45;break;}" (.num 45)).text).map
      (fun z => z.2.component.log) = some [.test true] := by kernel_rfl

theorem no_test : allAgreement false (sample "for(;;){break;}" .undef) = none := by kernel_rfl

theorem no_finish : allAgreement true
    (sample "for(;true;){continue;}" .undef) = none := by kernel_rfl

theorem no_update : allAgreement true
    (sample "var i;for(;false;++i){}" .undef) = none := by kernel_rfl

theorem no_unreachable : allAgreement false
    (sample "for(;false;){if(true){5;}}" .undef) = none := by kernel_rfl

end JsProof.JSCert.Typed.Invariant.Script.Comparison.Counted
