import JPreservationBridgeComponent

/-! A fragment reader decodes just the final statement. Full input
    consumption and agreement with the actual direct-eval parser are
    checked once for all such readers. -/
namespace JsProof.JSCert.Typed.Invariant.Script.Comparison.Statements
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

structure Grammar (α : Type) where
  component : α → Component
  last : (x : Statement) → Option (Image (fun a => (component a).statement) x)

variable {α : Type} {g : Grammar α} {xs : Arm} {x : α}
variable {strict : Bool} {a : Assertion} {obs : Observation} {w t : World}

def Grammar.items (g : Grammar α) : (ys : List Statement) →
    Option (Image (fun p : Arm × α => (g.component p.2).items p.1) ys)
  | [item] => do
    let y ← g.last item
    return ⟨([],y.val),by (conv => lhs; rw [y.property]); rfl⟩
  | .value v :: rest => do
    let x ← constant v
    let p ← g.items rest
    return ⟨(x.val :: p.val.1,p.val.2),by (conv => lhs; rw [x.property,p.property]); rfl⟩
  | _ => none

def Grammar.inspect (g : Grammar α) : (s : Completions.Flow.Script) →
    Option (Image (fun p : Arm × α => (g.component p.2).flow p.1) s)
  | ⟨[],.none,.block ys⟩ => do
    let p ← g.items ys
    return ⟨p.val,by (conv => lhs; rw [p.property]); rfl⟩
  | _ => none

def Component.Spelling (p : Component) (xs : Arm) (ts : Completions.Tokens) :=
  ts.map Runtime.Token.lexeme = words xs ++ p.spelling ∨
    (p.trailingSemi = true ∧ ts.map Runtime.Token.lexeme = words xs ++ p.spelling ++ [.semi])

instance (p : Component) (xs : Arm) (ts : Completions.Tokens) :
    Decidable (p.Spelling xs ts) := by unfold Component.Spelling; infer_instance

def Grammar.translate (g : Grammar α) (strict : Bool) (src : Values.Text) :
    Option (Arm × α) := do
  let ts ← Completions.nested src
  let view ← Completions.Flow.read false strict ts
  let p ← g.inspect view
  guard ((g.component p.val.2).Spelling p.val.1 ts)
  return p.val

def Component.Shared (p : Component) (strict : Bool) (src : Values.Text) (xs : Arm) :=
  ∃ ts, Completions.nested src = some ts ∧ p.Spelling xs ts ∧
    Completions.Flow.read false strict ts = some (p.flow xs)

theorem Grammar.translated {src} (ok : g.translate strict src = some (xs,x)) :
    (g.component x).Shared strict src xs := by
  unfold translate at ok
  obtain ⟨ts,scan,ok⟩ := GeneratorMeta.unpack ok
  obtain ⟨view,read,ok⟩ := GeneratorMeta.unpack ok
  obtain ⟨pair,_,ok⟩ := GeneratorMeta.unpack ok
  obtain ⟨_,tokens,eq⟩ := GeneratorMeta.unpack ok
  have same : pair.val = (xs,x) := Option.some.inj eq
  have tree := pair.property
  have exactTokens := ScopeEval.allowed tokens
  rw [same] at tree exactTokens
  exact ⟨ts,scan,exactTokens,read.trans (congrArg some tree)⟩

structure Linked (cfg : Input) (strict : Bool) (a : Assertion) (obs : Observation)
    (p : Component) (xs : Arm) (file : Prog) (o : Out) : Prop where
  text : p.Shared strict a.text xs
  legacy : Legacy cfg p xs strict file o
  modern : obs.raw = returned p.modern
  actual : obs.actual = p.modern
  expected : p.modern.datum = a.expected.datum
  events : obs.events = p.log
  message : obs.message = a.message.success
  agreement : observe (o.val.atN 1) = scalar a.expected ↔ p.agrees xs = true

theorem Law.paired {p : Component} (h : Law cfg p) (bridge : Projects (Execution.Derives cfg))
    (step : Completions.Step (driver false) strict w a obs t)
    (same : p.Shared strict a.text xs) :
    ∃ file o, Linked cfg strict a obs p xs file o := by
  obtain ⟨file,o,legacy⟩ := h.legacy_run bridge xs strict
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

def Grammar.fragment (g : Grammar α) : Fragment where
  classify strict a := (g.translate strict a.text).map fun pair =>
    (g.component pair.2).agrees pair.1
  relates cfg strict a obs file o := ∃ xs x, g.translate strict a.text = some (xs,x) ∧
    Linked cfg strict a obs (g.component x) xs file o

theorem Grammar.sound (bridge : Projects (Execution.Derives cfg))
    (ok : ∀ x, Law cfg (g.component x)) : g.fragment.Sound cfg := by
  intro strict w a obs t b step chosen
  simp only [fragment] at chosen
  cases read : g.translate strict a.text with
  | none => rw [read] at chosen; cases chosen
  | some pair =>
    rw [read] at chosen
    cases chosen
    have link := Grammar.translated (xs := pair.1) (x := pair.2) read
    obtain ⟨file,o,rel⟩ := (ok pair.2).paired bridge step link
    exact ⟨file,o,⟨_,_,read,rel⟩,rel.agreement⟩

end JsProof.JSCert.Typed.Invariant.Script.Comparison.Statements
