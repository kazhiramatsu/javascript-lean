import JPreservationBridgePersistentEvidence
import JPreservationBridgeMutableExamples

/-!
Re-use exactly the strict example texts, this time with one shared
global object. Reject initial built-ins, inherited names and arguments.
-/
namespace JsProof.JSCert.Typed.Invariant.Script.Comparison.Persistent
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
open Local (Parsed)
open Comparison.Mutable (Counter request)
open Property (Table Frame Current root caller readOwn admits admitted)
variable {base : St} {src : E .t_string} {file : Prog} {out : Out} {p : Counter}
  {item : Objects.Value} {word : Values.Text}

variable {w t : World} {obs : Observation} {hit : Bool}
variable {tests : List Assertion} {events : List Observation} {last : St}

open Comparison.Mutable (examples)

theorem selected_all : covered false examples = true := by kernel_rfl
theorem compared : examples.map (allAgreement false) =
    [some false,some true,some false,some true] := by kernel_rfl

theorem reject_strict : covered true examples = false := by kernel_rfl
theorem reject_builtin : admits (GeneratorMeta.ascii "Object") = false := by kernel_rfl
theorem reject_inherited : admits (GeneratorMeta.ascii "toString") = false := by kernel_rfl
theorem reject_implicit : admits (GeneratorMeta.ascii "arguments") = false := by kernel_rfl

theorem checked_history (bridge : Projects (Execution.Derives (configuration cfg examples))) :
    ∃ os t last, Completions.Sequence (driver false) false {} examples os t ∧
      History (configuration cfg examples) F.state_initial_0 {} examples os t last ∧
      Mirror last t ∧ Each (configuration cfg examples) F.state_initial_0 examples os last := by
  have ok := Comparison.Mutable.expected
  rw [Completions.both,Bool.and_eq_true] at ok
  obtain ⟨os,t,run⟩ := Completions.checked.mp ok.1
  obtain ⟨last,all⟩ := history bridge Mirror.start run (configured cfg examples) selected_all
  exact ⟨os,t,last,run,all,all.frame.1,all.each⟩

end JsProof.JSCert.Typed.Invariant.Script.Comparison.Persistent
