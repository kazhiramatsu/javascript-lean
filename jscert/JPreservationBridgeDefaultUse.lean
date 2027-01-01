import JPreservationBridgeDefaultExamples
import JPreservationEquivalence

/-! Reuse the full source replay, extending the existing fragments
    with switches with a default, including transfers. -/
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
variable {strict : Bool} {tests : List Assertion}

theorem all_agreement (cfg : Input) : complete.Sound cfg := complete_sound (execution_projects cfg)

theorem replay_all (cfg : Input) {src header body : String} {ts : Completions.Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : Completions.lexAll body = .ok ts) (read : Completions.parse ts = some tests)
    (ok : Completions.both (driver false) tests = true) (strict : Bool) :
    ∃ events target, FileEvidence cfg strict (script strict src) tests events target ∧
      complete.Each cfg strict tests events := by
  obtain ⟨events,target,proof⟩ := replay (execution_projects cfg) bind comment lex read ok strict
  exact ⟨events,target,proof,proof.comparisons (complete_sound (execution_projects cfg))⟩

end JsProof.JSCert.Typed.Invariant.Script.Comparison.DefaultCases
