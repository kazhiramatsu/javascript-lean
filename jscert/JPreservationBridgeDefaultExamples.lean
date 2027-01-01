import JPreservationBridgeDefaultRead
import JPreservationBridgeSwitchExamples

/-! Independent synthetic controls exercise a miss, a hit in each
    half, a cross-default match, prior payloads and early transfers. -/
namespace JsProof.JSCert.Typed.Invariant.Script.Comparison.DefaultCases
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
open Switch.Defaults

def examples :=
  [sample "9;switch(true){default:}" .undef,
   sample "4;switch(false){default:12;case true:13;}" (.num 13),
   sample "1;switch(2){case 2:8;default:}" (.num 8),
   sample "1;switch(2){case 2:8;default:break;}" (.num 8),
   sample "3;switch(2){case 2:8;case 1:break;default:10;}" (.num 8),
   sample "11;switch(null){case 1:8;default:7;case null:23;}" (.num 23),
   sample "8;switch(7){case 7:3;default:9;case 6:5;}" (.num 5),
   sample "do{switch('a'){default:4;case 'b':{7;continue;}}}while(false)" (.num 7),
   sample "9;do{switch(1){case 1:6;default:continue;}}while(false)" (.num 6),
   sample "3;do{switch(1){default:1;case 1:2;case 2:continue;}}while(false)" (.num 2)]

theorem expected : Completions.both (driver false) examples = true := by kernel_rfl

theorem compared (strict : Bool) :
    examples.map (allAgreement strict) =
      [some false,some false,some false,some false,some true,
       some true,some true,some false,some false,some true] := by
  cases strict <;> kernel_rfl

theorem later_match :
    (withDefault.grammar.translate true
      (sample "switch(5){case 8:1;default:2;case 5:3;break;case 5:4;}" (.num 3)).text).map
      (fun z => (withDefault.component z.2).log) = some [.branch (some (.num 5))] := by
  kernel_rfl

theorem missed_suffix :
    (withDefault.grammar.translate false
      (sample "switch(5){default:3;case 9:6;}" (.num 6)).text).map
      (fun z => let p := withDefault.component z.2
                (p.old,p.modern,p.log)) =
      some (some (.num 3),.num 6,[.branch none,.branch (some (.num 9))]) := by
  kernel_rfl

theorem reset_on_entry :
    (withDefault.grammar.translate true
      (sample "switch(7){case 7:99;default:}" (.num 99)).text).map
      (fun z => let p := withDefault.component z.2
                (p.old,p.modern)) = some (none,.num 99) := by
  kernel_rfl

theorem rejects_duplicate : allAgreement false
    (sample "switch(3){default:2;default:7;}" (.num 7)) = none := by kernel_rfl

theorem rejects_unvisited : allAgreement true
    (sample "switch(1){case 1:6;break;default:continue;}" (.num 6)) = none := by kernel_rfl

end JsProof.JSCert.Typed.Invariant.Script.Comparison.DefaultCases
