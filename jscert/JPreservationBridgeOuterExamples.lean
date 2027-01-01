import JPreservationBridgeOuterEntry
import JPreservationBridgePostExamples

/-! Synthetic controls distinguish a matching break from a matching
    continue. Only the latter evaluates the outer loop guard. -/
namespace JsProof.JSCert.Typed.Invariant.Script.Comparison.Outer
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

def controls :=
  [sample "15;outer:do{while(true){continue outer;17;}}while(false)" .undef,
   sample "21;outer:do{while(true){12;24;continue outer;55;}}while(false);" (.num 24),
   sample "31;outer:do{while(true){33;break outer;}}while(false)" (.num 33)]

theorem controls_evaluated : Completions.both (driver false) controls = true := by kernel_rfl

theorem controls_compared (mode : Bool) :
    controls.map (allAgreement mode) = [some false,some true,some true] := by
  cases mode <;> kernel_rfl

theorem tests_continue :
    (grammar.translate true
      (sample "outer:do{while(true){continue outer;}}while(false)" .undef).text).map
      (fun r => r.2.log) = some [.test true,.test false] := by kernel_rfl

theorem tests_break :
    (grammar.translate false
      (sample "outer:do{while(true){break outer;}}while(false)" .undef).text).map
      (fun r => r.2.log) = some [.test true] := by kernel_rfl

theorem excludes_self :
    allAgreement false
      (sample "outer:do{while(true){continue;}}while(false)" .undef) = none := by kernel_rfl

theorem excludes_unknown :
    allAgreement true
      (sample "outer:do{while(true){continue lost;}}while(false)" .undef) = none := by kernel_rfl

theorem excludes_split :
    allAgreement false
      (sample "outer:do{while(true){break\nouter;}}while(false)" .undef) = none := by kernel_rfl

theorem excludes_tail :
    allAgreement true
      (sample "outer:do{while(true){continue outer;}}while(false);7;" (.num 7)) = none := by
  kernel_rfl

end JsProof.JSCert.Typed.Invariant.Script.Comparison.Outer
