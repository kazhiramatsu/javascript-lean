import JPreservationBridgePersistentExamples
import JPreservationBridgeMutableUse

/-!
Replay the original non-strict test body and the corresponding ES5
evaluations. The companion strict replay remains available verbatim.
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

theorem replay_all (cfg : Input) {src header body : String} {ts : Completions.Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : Completions.lexAll body = .ok ts) (read : Completions.parse ts = some tests)
    (ok : Completions.both (driver false) tests = true) :
    ∃ events target, Evidence cfg (script false src) tests events target :=
  replay (execution_projects _) bind comment lex read ok

theorem repeated (cfg : Input) :
    ∃ os t last, Completions.Sequence (driver false) false {} examples os t ∧
      History (configuration cfg examples) F.state_initial_0 {} examples os t last ∧
      Mirror last t ∧ Each (configuration cfg examples) F.state_initial_0 examples os last :=
  checked_history (execution_projects _)

end JsProof.JSCert.Typed.Invariant.Script.Comparison.Persistent
