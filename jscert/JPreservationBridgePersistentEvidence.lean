import JPreservationBridgePersistentEach

/-!
The same pinned test body is read with the same driver as on the
Test262 side. The extra JSCert comparison is conditional on acceptance
of the closed, non-strict counter-loop subset.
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

variable {source : String} {target : World}

structure Evidence (base : Input) (source : String)
    (tests : List Assertion) (events : List Observation) (target : World) : Prop where
  parsed : ∃ ts, LexedWith Completions.lexAll false source ts ∧ Completions.parse ts = some tests
  run : Completions.Sequence (driver false) false {} tests events target
  nonempty : tests ≠ []
  length : events.length = tests.length
  chain : covered false tests = true →
    ∃ last, History (configuration base tests) F.state_initial_0 {} tests events target last

theorem Evidence.each (h : Evidence cfg source tests events target)
    (full : covered false tests = true) :
    ∃ last, Each (configuration cfg tests) F.state_initial_0 tests events last ∧
      Mirror last target ∧ last.val.atN 1 = F.state_initial_0.val.atN 1 ∧
      last.val.atN 2 = F.state_initial_0.val.atN 2 := by
  obtain ⟨last,all⟩ := h.chain full
  exact ⟨last,all.each,all.frame⟩

theorem replay {src header body : String} {ts : Completions.Tokens}
    (bridge : Projects (Execution.Derives (configuration cfg tests)))
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : Completions.lexAll body = .ok ts) (read : Completions.parse ts = some tests)
    (ok : Completions.both (driver false) tests = true) :
    ∃ events target, Evidence cfg (script false src) tests events target := by
  rw [Completions.both,Bool.and_eq_true] at ok
  obtain ⟨os,u,run⟩ := Completions.checked.mp ok.1
  exact ⟨os,u,⟨ts,lexedWith Completions.lexAll bind comment lex false,read⟩,run,
    Completions.nonempty read,run.length,history bridge Mirror.start run (configured cfg tests)⟩

end JsProof.JSCert.Typed.Invariant.Script.Comparison.Persistent
