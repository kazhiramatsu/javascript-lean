import JPreservationBridgeStatefulGrammar

/-! Bind a single-mode source replay to its parsed assertions, full
    modern observation sequence, and all recognized legacy derivations. -/
namespace JsProof.JSCert.Typed.Invariant.Script.Comparison.Stateful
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

variable {withScope strict : Bool} {w t : World}
variable {tests : List Assertion} {events : List Observation}

structure Evidence (withScope strict : Bool) (source : String)
    (tests : List Assertion) (events : List Observation) (target : World) : Prop where
  parsed : ∃ ts, LexedWith Completions.lexAll strict source ts ∧ Completions.parse ts = some tests
  run : Completions.Sequence (driver withScope) strict {} tests events target
  nonempty : tests ≠ []
  length : events.length = tests.length

theorem Sound.sequence {f : Fragment} (h : Sound withScope f cfg)
    (steps : Completions.Sequence (driver withScope) strict w tests events t) :
    f.Each cfg strict tests events := by
  induction steps with
  | done =>
    intro i _ _ bad
    cases i <;> cases bad
  | more step _ ih =>
    intro i a b found ok
    cases i with
    | zero =>
      cases found
      obtain ⟨file,o,rel,eq⟩ := h step ok
      exact ⟨_,file,o,rfl,rel,eq⟩
    | succ i => exact ih i a b found ok

theorem replay {f : Fragment} (sound : Sound withScope f cfg)
    {src header body : String} {ts : Completions.Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : Completions.lexAll body = .ok ts) (read : Completions.parse ts = some tests)
    (ok : Completions.check (driver withScope) strict tests = true) :
    ∃ events target, Evidence withScope strict (script strict src) tests events target ∧
      f.Each cfg strict tests events := by
  obtain ⟨os,u,run⟩ := Completions.checked.mp ok
  exact ⟨os,u,⟨⟨ts,lexedWith Completions.lexAll bind comment lex strict,read⟩,run,
    Completions.nonempty read,run.length⟩,sound.sequence run⟩

end JsProof.JSCert.Typed.Invariant.Script.Comparison.Stateful
