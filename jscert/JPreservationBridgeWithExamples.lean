import JPreservationBridgeWithRead
import JPreservationBridgeExamples

/-! A missing payload can pick up a previous value across the with
    boundary in ES5. An explicit payload survives in both editions. -/
namespace JsProof.JSCert.Typed.Invariant.Script.Comparison.WithScopes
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
open Statements (Component Grammar)
open JsProof.Test262.Completions.Flow (evaluation_grows)

def examples :=
  [sample "98;with({}){}" .undef,
   sample "4;with({}){53;}" (.num 53),
   sample "1;do{26;with({}){break;}34;}while(false)" .undef,
   sample "1;do{26;with({}){9;continue;}34;}while(false);" (.num 9),
   sample "do{with({}){continue;}}while(false)" .undef]

theorem expected : Completions.check (driver true) false examples = true := by kernel_rfl

theorem compared : examples.map (allAgreement false) =
    [some false,some true,some false,some true,some true] := by kernel_rfl

theorem tested : (Stateful.decode grammar true false
    (sample "do{with({}){continue;}}while(false)" .undef).text).map
      (fun x => x.2.component.log) = some [.test false] := by kernel_rfl

theorem skipped : (Stateful.decode grammar true false
    (sample "do{with({}){break;}}while(false)" .undef).text).map
      (fun x => x.2.component.log) = some [] := by kernel_rfl

theorem reject_init : allAgreement false (sample "with({x:1}){}" .undef) = none := by kernel_rfl

theorem reject_skipped : allAgreement false
    (sample "do{with({}){break;}badName;}while(false)" .undef) = none := by kernel_rfl

theorem reject_loop : allAgreement false
    (sample "do{with({}){continue;}}while(true)" .undef) = none := by kernel_rfl

end JsProof.JSCert.Typed.Invariant.Script.Comparison.WithScopes
