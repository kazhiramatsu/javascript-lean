import JPreservationBridgeSoloExamples
import JPreservationEquivalence

/-!
Public entry points for a single control statement and the combined
checker. Matching cases come with direct-eval and whole-script runs,
and the per-file interface reuses the original parsed list.
-/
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


theorem single_runs (cfg : Input) {src : Values.Text} {q : Solo}
    (parsed : soloTranslate strict src = some q) :
    SharedSolo strict src q ∧
    (∀ s, q.flow.run 24 8 s = some (⟨.normal,q.current⟩,q.after s)) ∧
    (∃ file o, LegacySolo cfg q strict file o ∧
      observe (o.val.atN 1) = scalar (q.current.getD .undef) ∧
      (o.val.atN 1 = encode ⟨.normal,q.current⟩ ↔ q.old.isSome = q.current.isSome)) := by
  have bridge := execution_projects cfg
  obtain ⟨file,o,old⟩ := q.legacy_run bridge strict
  refine ⟨solo_translated parsed,fun s =>
    q.flow.grows (by decide : 4 ≤ 24) (by decide : 1 ≤ 8) _ _ _ (q.runs s),file,o,old,?_⟩
  rw [(q.legacy_iff bridge old.same).mp old.executed]
  exact ⟨q.observed,q.slot_iff⟩

theorem all_agreement (cfg : Input) :
    combined.Sound cfg := combined_sound (execution_projects cfg)

theorem combined_results {target : World}
    (evidence : FileEvidence cfg strict source tests events target) :
    combined.Each cfg strict tests events := evidence.comparisons (combined_sound (execution_projects cfg))

theorem replay_all (cfg : Input) {src header body : String} {ts : Completions.Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : Completions.lexAll body = .ok ts) (read : Completions.parse ts = some tests)
    (ok : Completions.both (driver false) tests = true) (strict : Bool) :
    ∃ events target, FileEvidence cfg strict (script strict src) tests events target ∧
      combined.Each cfg strict tests events := by
  obtain ⟨events,target,proof⟩ := replay (execution_projects cfg) bind comment lex read ok strict
  exact ⟨events,target,proof,proof.comparisons (combined_sound (execution_projects cfg))⟩

theorem slot_difference (cfg : Input) (strict : Bool) :
    ∃ obs target file o, Completions.Step (driver false) strict {} slotDemo obs target ∧
      SoloPairing cfg strict slotDemo obs (.emptyIf (.number 9)) file o ∧
      o.val.atN 1 ≠ encode obs.raw ∧ observe (o.val.atN 1) = scalar obs.actual :=
  distinct_slots (execution_projects cfg) strict

end JsProof.JSCert.Typed.Invariant.Script.Comparison
