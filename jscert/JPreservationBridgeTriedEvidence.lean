import JPreservationBridgeTriedEach

/-!
Each old result is determined for all derivations of its actual call.
A reported disagreement therefore cannot be removed by choosing a
different derivation. An unclassified assertion supplies no conclusion.
-/
namespace JsProof.JSCert.Typed.Invariant.Script.Comparison.Tried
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

variable {source : String} {target : World}

theorem Pairing.classifies (h : Pairing cfg strict base w a obs t p src file post out)
    {alt : Out} (run : Execution.Derives cfg (request base (Global.entry strict) src alt)) :
    allAgreement strict a = some true ↔ (alt.val.atN 1).atN 1 = scalar a.expected := by
  have same := ((h.legacy.exact alt).mp run).trans h.legacy.result.symm
  rw [same,h.classified,Option.some.injEq,h.agreement]

theorem Pairing.disagrees (h : Pairing cfg strict base w a obs t p src file post out)
    {alt : Out} (run : Execution.Derives cfg (request base (Global.entry strict) src alt)) :
    (alt.val.atN 1).atN 1 ≠ scalar a.expected := by
  intro same
  have hit := (h.classifies run).mpr same
  rw [h.classified] at hit
  cases hit

structure Evidence (base : Input) (strict : Bool) (source : String)
    (tests : List Assertion) (events : List Observation) (target : World) : Prop where
  parsed : ∃ ts, LexedWith Completions.lexAll strict source ts ∧ Completions.parse ts = some tests
  run : Completions.Sequence (driver false) strict {} tests events target
  nonempty : tests ≠ []
  length : events.length = tests.length
  chain : covered strict tests = true →
    ∃ last, History (configuration base strict tests) strict F.state_initial_0 {} tests events target last

theorem Evidence.each (h : Evidence cfg strict source tests events target)
    (full : covered strict tests = true) :
    ∃ last, Each (configuration cfg strict tests) strict F.state_initial_0 tests events last ∧
      Ready strict last target ∧ Later F.state_initial_0.val last.val := by
  obtain ⟨last,all⟩ := h.chain full
  exact ⟨last,all.each,all.last_state⟩

theorem checked (strict : Bool) (ok : Completions.both (driver false) tests = true) :
    ∃ os t, Completions.Sequence (driver false) strict {} tests os t := by
  rw [Completions.both,Bool.and_eq_true] at ok
  cases strict
  · exact Completions.checked.mp ok.1
  · exact Completions.checked.mp ok.2

theorem replay {src header body : String} {ts : Completions.Tokens}
    (bridge : Projects (Execution.Derives (configuration cfg strict tests)))
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : Completions.lexAll body = .ok ts) (read : Completions.parse ts = some tests)
    (ok : Completions.both (driver false) tests = true) :
    ∃ events target, Evidence cfg strict (script strict src) tests events target := by
  obtain ⟨os,u,run⟩ := checked strict ok
  exact ⟨os,u,⟨ts,lexedWith Completions.lexAll bind comment lex strict,read⟩,run,
    Completions.nonempty read,run.length,
    history bridge (Ready.initial strict) run (configured cfg strict tests)⟩

end JsProof.JSCert.Typed.Invariant.Script.Comparison.Tried
