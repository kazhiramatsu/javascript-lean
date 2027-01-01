import JPreservationBridgeCountdownExamples
import JPreservationEquivalence

/-!
Both eval modes project to the reference judgment. Matching a successful
Test262 assertion is a separate property, computed per statement.
-/
namespace JsProof.JSCert.Typed.Invariant.Script.Comparison.Countdown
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
open Local (Parsed FreshEval strictRoot inEval)
open Comparison.Mutable (request)
open Property (Table Frame Current root caller readOwn admits admitted)
variable {base start : St} {src : E .t_string} {file : Prog} {out : Out} {p : Program}
  {item : Objects.Value} {n : Nat} {hit : Bool}

variable {w t : World} {obs : Observation}

variable {tests : List Assertion} {events : List Observation} {last : St}

theorem replay_all (cfg : Input) {src header body : String} {ts : Completions.Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : Completions.lexAll body = .ok ts) (read : Completions.parse ts = some tests)
    (ok : Completions.both (driver false) tests = true) (strict : Bool) :
    ∃ events target, Evidence cfg strict (script strict src) tests events target :=
  replay (execution_projects _) bind comment lex read ok

theorem repeated (cfg : Input) (strict : Bool) :
    ∃ os t last, Completions.Sequence (driver false) strict {} examples os t ∧
      History (configuration cfg strict examples) strict F.state_initial_0 {} examples os t last ∧
      Each (configuration cfg strict examples) strict F.state_initial_0 examples os last :=
  checked_history (execution_projects _)

end JsProof.JSCert.Typed.Invariant.Script.Comparison.Countdown
