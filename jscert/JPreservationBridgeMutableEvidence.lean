import JPreservationBridgeMutableEach

/-!
The source-bound comparison consumes the actual both-mode check as
evidence for Edition 16. Only its strict run is projected to JSCert
here. A false comparison still requires a successful Edition 16 step
and a unique, different ES5 completion.
-/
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

variable {tests : List Assertion} {events : List Observation} {target : World}
  {source : String}

structure Evidence (base : Input) (source : String)
    (tests : List Assertion) (events : List Observation) (target : World) : Prop where
  parsed : ∃ ts, LexedWith Completions.lexAll true source ts ∧ Completions.parse ts = some tests
  run : Completions.Sequence (driver false) true {} tests events target
  nonempty : tests ≠ []
  length : events.length = tests.length
  chain : covered true tests = true →
    ∃ last, History (configuration base tests) (Global.entry true)
      strictRoot {} tests events target last

theorem Evidence.each (h : Evidence cfg source tests events target)
    (full : covered true tests = true) :
    ∃ last, Each (configuration cfg tests) (Global.entry true) 1 tests events last ∧
      target.globals = [] ∧ FreshEval last (Global.entry true) (1 + tests.length) ∧
      last.val.atN 0 = F.state_initial_0.val.atN 0 := by
  obtain ⟨last,all⟩ := h.chain full
  obtain ⟨out,allocation,heap,_⟩ := all.frame
  exact ⟨last,all.each,out,allocation,heap⟩

theorem replay {src header body : String} {ts : Completions.Tokens}
    (bridge : Projects (Execution.Derives (configuration cfg tests)))
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : Completions.lexAll body = .ok ts) (read : Completions.parse ts = some tests)
    (ok : Completions.both (driver false) tests = true) :
    ∃ events target, Evidence cfg (script true src) tests events target := by
  rw [Completions.both,Bool.and_eq_true] at ok
  obtain ⟨os,u,run⟩ := Completions.checked.mp ok.2
  exact ⟨os,u,⟨ts,lexedWith Completions.lexAll bind comment lex true,read⟩,run,
    Completions.nonempty read,run.length,
    history bridge strictRoot (Local.root_mode true) run (configured cfg tests)⟩

end JsProof.JSCert.Typed.Invariant.Script.Comparison.Mutable
