import JPreservationBridgePostExamples
import JPreservationEquivalence

/-! Entry points consuming the same parser, assertion list and raw source
    as the shared CompletionFlow replay. -/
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
variable {strict : Bool} {src : Values.Text} {tests : List Assertion} {p : Trial}

theorem translated_runs (cfg : Input) (ok : translate strict src = some p) :
    Shared strict src p ∧
    (∀ s, p.flow.run 24 8 s = some (returned p.modern,p.after s)) ∧
    (∃ file o, Legacy cfg p strict file o ∧
      (observe (o.val.atN 1) = scalar p.modern ↔ p.same = true)) := by
  have bridge := execution_projects cfg
  obtain ⟨file,o,old⟩ := p.legacy_run bridge strict
  refine ⟨translated ok,fun s =>
    p.flow.grows (by decide : 6 ≤ 24) (by decide : 1 ≤ 8) _ _ _ (p.runs s),file,o,old,?_⟩
  rw [(p.legacy_iff bridge old.same).mp old.executed]
  change observe (encode ⟨.normal,p.old⟩) = _ ↔ _
  rw [observed,same_scalar]
  exact p.criterion

theorem all_agreement (cfg : Input) : complete.Sound cfg := complete_sound (execution_projects cfg)

theorem replay_all (cfg : Input) {src header body : String} {ts : Completions.Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : Completions.lexAll body = .ok ts) (read : Completions.parse ts = some tests)
    (ok : Completions.both (driver false) tests = true) (strict : Bool) :
    ∃ events target, FileEvidence cfg strict (script strict src) tests events target ∧
      complete.Each cfg strict tests events := by
  obtain ⟨events,target,proof⟩ := replay (execution_projects cfg) bind comment lex read ok strict
  exact ⟨events,target,proof,proof.comparisons (complete_sound (execution_projects cfg))⟩

end JsProof.JSCert.Typed.Invariant.Script.Comparison.Posted
