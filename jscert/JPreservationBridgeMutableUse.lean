import JPreservationBridgeMutableExamples
import JPreservationEquivalence

/-! Eliminate the projection premise for a full strict completion-flow
    source. The extra ES5 claim is restricted to covered inputs. -/
namespace JsProof.JSCert.Typed.Invariant.Script.Comparison.Mutable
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
open Local (Parsed FreshEval strictRoot inEval singleArg callEval configure)
variable {base : St} {caller : Ctx} {n : Nat} {src : E .t_string} {file : Prog}
  {out : Out} {p : Counter}

variable {tests : List Assertion}

theorem replay_all (cfg : Input) {src header body : String} {ts : Completions.Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : Completions.lexAll body = .ok ts) (read : Completions.parse ts = some tests)
    (ok : Completions.both (driver false) tests = true) :
    ∃ events target, Evidence cfg (script true src) tests events target :=
  replay (execution_projects _) bind comment lex read ok

theorem repeated (cfg : Input) :
    ∃ os t last, Completions.Sequence (driver false) true {} examples os t ∧
      History (configuration cfg examples) (Global.entry true) strictRoot {} examples os t last ∧
      FreshEval last (Global.entry true) 5 ∧
      Each (configuration cfg examples) (Global.entry true) 1 examples os last :=
  checked_history (execution_projects _)

end JsProof.JSCert.Typed.Invariant.Script.Comparison.Mutable
