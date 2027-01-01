import JPreservationBridgeSwitchRead
import JPreservationBridgeOuterExamples

/-! Independent synthetic cases for misses, fall-through, duplicate
    keys and payloads carried by control transfers. -/
namespace JsProof.JSCert.Typed.Invariant.Script.Comparison.Cases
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

def controls :=
  [sample "90;switch(true){}" .undef,
   sample "18;switch(2){case 1: 73;}" .undef,
   sample "73;switch(null){case null:break;}" .undef,
   sample "70;switch('b'){case 'a':66;case 'b':{ 93;break; }}" (.num 93),
   sample "51;switch(3){case 3:6;case 3:break;case 4:8;}" (.num 6),
   sample "61;do{switch('q'){case 'q':{continue;}}}while(false);" .undef,
   sample "do{switch(true){case true:34;case null:continue;}}while(false)" (.num 34)]

theorem expected : Completions.both (driver false) controls = true := by kernel_rfl

theorem compared (strict : Bool) :
    controls.map (allAgreement strict) =
      [some false,some false,some false,some true,some true,some false,some true] := by
  cases strict <;> kernel_rfl

theorem duplicate_first :
    (withoutDefault.grammar.translate false
      (sample "switch(5){case 5:7;break;case 5:13;}" (.num 7)).text).map
      (fun z => (withoutDefault.component z.2).log) = some [.branch (some (.num 5))] := by
  kernel_rfl

theorem visits_later :
    (withoutDefault.grammar.translate true
      (sample "do{switch(4){case 4:33;case 5:continue;}}while(false)" (.num 33)).text).map
      (fun z => (withoutDefault.component z.2).log) =
      some [.branch (some (.num 4)),.branch (some (.num 5)),.test false] := by
  kernel_rfl

theorem rejects_dead_continue : allAgreement true
    (sample "switch(8){case 3:continue;}" .undef) = none := by kernel_rfl

theorem rejects_suffix : allAgreement false
    (sample "switch(22){case 0:;}99;" (.num 99)) = none := by kernel_rfl

theorem rejects_rounded : (selector (.num (2^53+1))).isSome = false := by kernel_rfl

theorem last_key : (selector (.num (2^53))).isSome = true := by kernel_rfl

end JsProof.JSCert.Typed.Invariant.Script.Comparison.Cases
