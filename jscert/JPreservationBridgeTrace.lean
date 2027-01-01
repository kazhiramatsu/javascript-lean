import JPreservationBridgeCompare
import JPreservationBridgeRead

/-!
Lift comparisons through an actual Test262 direct-eval step and
through an ordered sequence of assertions. No check assumes that a
source comparison passes. The Pass theorem additionally transports
the expected values and messages of the already checked Test262 file.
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


structure Pairing (cfg : Input) (strict : Bool) (a : Assertion) (obs : Observation)
    (prior : Constant) (p : Construct) (file : Prog) (o : Out) : Prop where
  text : Shared strict a.text prior p
  legacy : LegacyRun cfg p prior strict file o
  modern : obs.raw = Completions.returned p.modern
  actual : obs.actual = p.modern
  expected : p.modern.datum = a.expected.datum
  events : obs.events = p.events
  message : obs.message = a.message.success
  agreement : observe (o.val.atN 1) = scalar a.expected ↔ p.payload.isSome = true

theorem step_values
    (step : Completions.Step (driver false) strict w a obs t)
    (same : Shared strict a.text prior p) :
    obs.raw = Completions.returned p.modern ∧ obs.actual = p.modern ∧
    p.modern.datum = a.expected.datum ∧ obs.events = p.events := by
  obtain ⟨ts,scan,_,parsed⟩ := same
  obtain ⟨tokens,view,s,lex,read,run,seen,_⟩ := step.computation
  have tok := Option.some.inj (lex.symm.trans scan)
  subst tokens
  have script := Option.some.inj (read.symm.trans parsed)
  subst view
  obtain ⟨raw,post⟩ := p.modern_result prior (depth := 24) (rounds := 8)
    (s := (w.publish a.sink .undef).enter strict false) run
  have eq : obs.actual = p.modern := by rw [step.value,raw]; rfl
  have expected := step.agrees
  rw [eq] at expected
  refine ⟨raw,eq,expected,?_⟩
  have log := congrArg Observation.events seen
  change obs.events = s.log at log
  rw [post] at log
  exact log

theorem step_paired (bridge : Projects (Execution.Derives cfg))
    (step : Completions.Step (driver false) strict w a obs t)
    (same : Shared strict a.text prior p) :
    ∃ file o, Pairing cfg strict a obs prior p file o := by
  obtain ⟨raw,actual,expected,events⟩ := step_values step same
  obtain ⟨file,o,past⟩ := p.legacy_run bridge prior strict
  refine ⟨file,o,same,past,raw,actual,expected,events,step.message,?_⟩
  rw [(p.legacy_iff bridge past.same).mp past.executed]
  change scalar (p.legacy prior) = scalar a.expected ↔ _
  rw [same_scalar,← expected]
  exact p.payload_iff prior

def Pairs (cfg : Input) (strict : Bool) (tests : List Assertion) (events : List Observation) :=
  ∀ (i : Nat) (a : Assertion), tests[i]? = some a → ∀ prior p, translate strict a.text = some (prior,p) →
    ∃ obs file o, events[i]? = some obs ∧ Pairing cfg strict a obs prior p file o

theorem sequence_pairs (bridge : Projects (Execution.Derives cfg))
    (steps : Completions.Sequence (driver false) strict w tests events t) :
    Pairs cfg strict tests events := by
  induction steps with
  | done =>
    intro i _ bad
    cases i <;> cases bad
  | more step _ ih =>
    intro i a read prior p same
    cases i with
    | zero =>
      cases read
      obtain ⟨file,o,pair⟩ := step_paired bridge step (translated same)
      exact ⟨_,file,o,rfl,pair⟩
    | succ i => exact ih i a read prior p same

def covered (strict : Bool) (tests : List Assertion) : Bool :=
  tests.all fun a => (translate strict a.text).isSome

theorem Pairs.each (h : Pairs cfg strict tests events) (all : covered strict tests = true)
    {i : Nat} (found : tests[i]? = some a) :
    ∃ prior p obs file o, translate strict a.text = some (prior,p) ∧
      events[i]? = some obs ∧ Pairing cfg strict a obs prior p file o := by
  have selected : (translate strict a.text).isSome = true :=
    List.all_eq_true.mp all a (List.mem_of_getElem? found)
  cases hit : translate strict a.text with
  | none => rw [hit] at selected; cases selected
  | some pair =>
    obtain ⟨obs,file,o,here,related⟩ := h i a found pair.1 pair.2 hit
    exact ⟨_,_,obs,file,o,rfl,here,related⟩

end JsProof.JSCert.Typed.Invariant.Script.Comparison
