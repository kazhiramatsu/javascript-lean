import JPreservationBridgeWithExamples
import JPreservationEquivalence

/-! The driver that admits with statements checks non-strict script
    evaluation. Each recognized assertion has its own post-state. -/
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

variable {tests : List Assertion}

theorem all_agreement (cfg : Input) : Stateful.Sound true complete cfg :=
  complete_sound (execution_projects cfg)

theorem replay_all (cfg : Input) {src header body : String} {ts : Completions.Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : Completions.lexAll body = .ok ts) (read : Completions.parse ts = some tests)
    (ok : Completions.check (driver true) false tests = true) :
    ∃ events target, Stateful.Evidence true false (script false src) tests events target ∧
      complete.Each cfg false tests events :=
  Stateful.replay (complete_sound (execution_projects cfg)) bind comment lex read ok

end JsProof.JSCert.Typed.Invariant.Script.Comparison.WithScopes
