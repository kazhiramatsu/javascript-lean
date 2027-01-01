import JPreservationBridgeExamples
import JPreservationEquivalence

/-!
Public comparison theorems. The JSCert judgment starts the translated
declaration-free script at its initial state. The Edition 16 execution
is the nested script of the direct eval assertion. This does not
identify their heaps or assume an ES5 model of the Test262 harness.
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


theorem translated_runs (cfg : Input) {src : Values.Text}
    (ok : translate strict src = some (prior,p)) :
    Shared strict src prior p ∧
    (∀ s, (p.flow prior).run 24 8 s = some (Completions.returned p.modern,p.after s)) ∧
    (∃ file o, LegacyRun cfg p prior strict file o ∧
      (observe (o.val.atN 1) = scalar p.modern ↔ p.payload.isSome = true)) := by
  have bridge := execution_projects cfg
  obtain ⟨file,o,old⟩ := p.legacy_run bridge prior strict
  refine ⟨translated ok,fun s => p.driver prior s (by decide) (by decide),file,o,old,?_⟩
  rw [(p.legacy_iff bridge old.same).mp old.executed]
  exact (same_scalar _ _).trans (p.payload_iff prior)

theorem step_comparison (cfg : Input)
    (step : Completions.Step (driver false) strict w a obs t)
    (ok : translate strict a.text = some (prior,p)) :
    ∃ file o, Pairing cfg strict a obs prior p file o :=
  step_paired (execution_projects cfg) step (translated ok)

theorem from_certificate (cfg : Input) (pass : Completions.Pass (driver false) strict source) :
    ∃ tests events target, FileEvidence cfg strict source tests events target :=
  from_pass (execution_projects cfg) pass

theorem replay_both (cfg : Input) {src header body : String} {ts : Completions.Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : Completions.lexAll body = .ok ts) (read : Completions.parse ts = some tests)
    (ok : Completions.both (driver false) tests = true) (strict : Bool) :
    ∃ events target, FileEvidence cfg strict (script strict src) tests events target :=
  replay (execution_projects cfg) bind comment lex read ok strict

theorem demo (cfg : Input) (strict : Bool) :
    ∃ events target, FileEvidence cfg strict (script strict demoSource) demoCases events target ∧
      (∃ obs prior p file o, events[0]? = some obs ∧ Pairing cfg strict demoLeft obs prior p file o ∧
        observe (o.val.atN 1) ≠ scalar demoLeft.expected) ∧
      (∃ obs prior p file o, events[1]? = some obs ∧ Pairing cfg strict demoRight obs prior p file o ∧
        observe (o.val.atN 1) = scalar demoRight.expected) :=
  demo_checked (execution_projects cfg) strict

end JsProof.JSCert.Typed.Invariant.Script.Comparison
