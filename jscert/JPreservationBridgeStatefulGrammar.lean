import JPreservationBridgeStateful

/-! Pair an actual assertion step with the corresponding stateful
    script. The source is scanned once by the selected modern driver;
    the legacy grammar verifies the entire token sequence. -/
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

variable {withScope strict : Bool} {src : Values.Text} {xs : Arm}
variable {α : Type} {g : Grammar α} {x : α} {heap : T}
variable {a : Assertion} {obs : Observation} {w t : World}

def decode (g : Grammar α) (withScope strict : Bool) (src : Values.Text) :
    Option (Arm × α) := do
  let ts ← Completions.nested src
  let view ← Completions.Flow.read withScope strict ts
  let p ← g.inspect view
  guard ((g.component p.val.2).Spelling p.val.1 ts)
  return p.val

def Shared (withScope strict : Bool) (p : Component) (src : Values.Text) (xs : Arm) :=
  ∃ ts, Completions.nested src = some ts ∧ p.Spelling xs ts ∧
    Completions.Flow.read withScope strict ts = some (p.flow xs)

theorem translated (ok : decode g withScope strict src = some (xs,x)) :
    Shared withScope strict (g.component x) src xs := by
  unfold decode at ok
  obtain ⟨ts,scan,ok⟩ := GeneratorMeta.unpack ok
  obtain ⟨view,read,ok⟩ := GeneratorMeta.unpack ok
  obtain ⟨pair,_,ok⟩ := GeneratorMeta.unpack ok
  obtain ⟨_,tokens,eq⟩ := GeneratorMeta.unpack ok
  have same : pair.val = (xs,x) := Option.some.inj eq
  have tree := pair.property
  have exactTokens := ScopeEval.allowed tokens
  rw [same] at tree exactTokens
  exact ⟨ts,scan,exactTokens,read.trans (congrArg some tree)⟩

structure Linked (cfg : Input) (withScope strict : Bool) (a : Assertion) (obs : Observation)
    (p : Component) (xs : Arm) (heap : T) (file : Prog) (o : Out) : Prop where
  text : Shared withScope strict p a.text xs
  legacy : Legacy cfg strict p xs heap file o
  modern : obs.raw = returned p.modern
  actual : obs.actual = p.modern
  expected : p.modern.datum = a.expected.datum
  events : obs.events = p.log
  message : obs.message = a.message.success
  agreement : observe (o.val.atN 1) = scalar a.expected ↔ p.agrees xs = true

theorem Law.paired {p : Component} (h : Law cfg strict p heap)
    (bridge : Projects (Execution.Derives cfg))
    (step : Completions.Step (driver withScope) strict w a obs t)
    (same : Shared withScope strict p a.text xs) :
    ∃ file o, Linked cfg withScope strict a obs p xs heap file o := by
  obtain ⟨file,o,legacy⟩ := h.legacy_run bridge xs
  obtain ⟨ts,scan,words,parsed⟩ := same
  obtain ⟨tokens,view,s,lex,read,run,seen,_⟩ := step.computation
  have tok := Option.some.inj (lex.symm.trans scan)
  subst tokens
  have script := Option.some.inj (read.symm.trans parsed)
  subst view
  let start := (w.publish a.sink .undef).enter strict false
  have raw := (Prod.mk.inj (Option.some.inj (run.symm.trans (h.runs xs start)))).1
  obtain ⟨post,_,out⟩ := h.compare bridge (d := 24) (r := 8)
    (s := start) legacy.same legacy.executed run
  have eq : obs.actual = p.modern := by rw [step.value,raw]; rfl
  have expected := step.agrees
  rw [eq] at expected
  have log := congrArg Observation.events seen
  change obs.events = s.log at log
  rw [post] at log
  refine ⟨file,o,⟨ts,scan,words,parsed⟩,legacy,raw,eq,expected,log,step.message,?_⟩
  rw [← (same_scalar _ _).mpr expected,← eq,step.value]
  exact out

def fragment (g : Grammar α) (withScope : Bool) (post : α → T) : Fragment where
  classify strict a := (decode g withScope strict a.text).map fun pair =>
    (g.component pair.2).agrees pair.1
  relates cfg strict a obs file o := ∃ xs x, decode g withScope strict a.text = some (xs,x) ∧
    Linked cfg withScope strict a obs (g.component x) xs (post x) file o

def Sound (withScope : Bool) (f : Fragment) (cfg : Input) :=
  ∀ {strict w a obs t b}, Completions.Step (driver withScope) strict w a obs t →
    f.classify strict a = some b →
    ∃ file o, f.relates cfg strict a obs file o ∧
      (observe (o.val.atN 1) = scalar a.expected ↔ b = true)

theorem sound {post : α → T} (bridge : Projects (Execution.Derives cfg))
    (ok : ∀ strict x, Law cfg strict (g.component x) (post x)) :
    Sound withScope (fragment g withScope post) cfg := by
  intro strict w a obs t b step chosen
  simp only [fragment] at chosen
  cases read : decode g withScope strict a.text with
  | none => rw [read] at chosen; cases chosen
  | some pair =>
    rw [read] at chosen
    cases chosen
    have link := translated (xs := pair.1) (x := pair.2) read
    obtain ⟨file,o,rel⟩ := (ok strict pair.2).paired bridge step link
    exact ⟨file,o,⟨_,_,read,rel⟩,rel.agreement⟩

end JsProof.JSCert.Typed.Invariant.Script.Comparison.Stateful
