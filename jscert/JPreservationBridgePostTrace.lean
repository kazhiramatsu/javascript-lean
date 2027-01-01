import JPreservationBridgePostCriterion

/-! Preserve direct-eval logs and the exact global JSCert run for
    each selected do-while assertion in the same Test262 file. -/
namespace JsProof.JSCert.Typed.Invariant.Script.Comparison.Posted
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
variable {strict : Bool} {a : Assertion} {obs : Observation} {w t : World} {p : Trial}

structure Linked (cfg : Input) (strict : Bool) (a : Assertion) (obs : Observation)
    (p : Trial) (file : Prog) (o : Out) : Prop where
  text : Shared strict a.text p
  legacy : Legacy cfg p strict file o
  modern : obs.raw = returned p.modern
  actual : obs.actual = p.modern
  expected : p.modern.datum = a.expected.datum
  events : obs.events = p.body.done
  message : obs.message = a.message.success
  agreement : observe (o.val.atN 1) = scalar a.expected ↔ p.same = true

theorem paired (bridge : Projects (Execution.Derives cfg))
    (step : Completions.Step (driver false) strict w a obs t)
    (same : Shared strict a.text p) :
    ∃ file o, Linked cfg strict a obs p file o := by
  obtain ⟨file,o,legacy⟩ := p.legacy_run bridge strict
  obtain ⟨ts,scan,words,parsed⟩ := same
  obtain ⟨tokens,view,s,lex,read,run,seen,_⟩ := step.computation
  have tok := Option.some.inj (lex.symm.trans scan)
  subst tokens
  have script := Option.some.inj (read.symm.trans parsed)
  subst view
  have raw := (p.modern_result (d := 24) (r := 8)
    (s := (w.publish a.sink .undef).enter strict false) run).1
  obtain ⟨post,_,out⟩ := p.compare bridge (d := 24) (r := 8)
    (s := (w.publish a.sink .undef).enter strict false) legacy.same legacy.executed run
  have eq : obs.actual = p.modern := by rw [step.value,raw]; rfl
  have expected := step.agrees
  rw [eq] at expected
  have log := congrArg Observation.events seen
  change obs.events = s.log at log
  rw [post] at log
  refine ⟨file,o,⟨ts,scan,words,parsed⟩,legacy,raw,eq,expected,log,step.message,?_⟩
  rw [← (same_scalar _ _).mpr expected,← eq,step.value]
  exact out

def post : Fragment where
  classify strict a := (translate strict a.text).map Trial.same
  relates cfg strict a obs file o := ∃ p, Linked cfg strict a obs p file o

theorem post_sound (bridge : Projects (Execution.Derives cfg)) : post.Sound cfg := by
  intro strict w a obs t b step chosen
  simp only [post] at chosen
  cases h : translate strict a.text with
  | none => rw [h] at chosen; cases chosen
  | some p =>
    rw [h] at chosen
    cases chosen
    obtain ⟨file,o,rel⟩ := paired bridge step (translated h)
    exact ⟨file,o,⟨_,rel⟩,rel.agreement⟩

def complete := combined.merge post
def allAgreement := complete.classify

theorem complete_sound (bridge : Projects (Execution.Derives cfg)) : complete.Sound cfg :=
  Fragment.Sound.merge (combined_sound bridge) (post_sound bridge)

theorem prior_unchanged {b : Bool} (found : Comparison.allAgreement strict a = some b) :
    allAgreement strict a = some b := by
  unfold Comparison.allAgreement at found
  simp only [allAgreement,complete,Fragment.merge,found]

end JsProof.JSCert.Typed.Invariant.Script.Comparison.Posted
