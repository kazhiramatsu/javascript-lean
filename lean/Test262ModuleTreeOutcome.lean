import Test262ModuleTreeDrive

/-!
The certificate requires completion of every supplied module, fulfillment
of the top-level capability, a quiet job queue, successful assertions and
one successful host report. Exhausted evaluation cannot certify a graph.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ModuleTree
open Values

open ModuleAsync (normal)
open Objects

def delivered (s : World) : Bool :=
  match s.engine.lookup 0 with
  | some (.settled (.fulfilled (.scalar .undef))) => true
  | _ => false

theorem delivered_ok {s : World} (h : delivered s = true) :
    s.engine.lookup 0 = some (.settled normal) := by
  unfold delivered at h
  split at h
  next found => exact found
  next => contradiction

def closed (g : Graph) (s : World) : Bool :=
  s.pending.isEmpty && s.engine.queue.isEmpty && s.engine.unhandled.isEmpty &&
    delivered s && Modules.distinct s.started && Modules.distinct s.finished &&
    g.all (fun src => includesName src.name s.started && includesName src.name s.finished)

def accepted (g : Graph) (s : World) : Bool :=
  closed g s && !s.failed && !s.checks.isEmpty && s.checks.all id && decide (s.reports = [false])

structure Accepted (g : Graph) (s : World) : Prop where
  released : s.pending = []
  quiet : s.engine.queue = []
  handled : s.engine.unhandled = []
  result : s.engine.lookup 0 = some (.settled normal)
  onceStarted : Modules.distinct s.started = true
  onceFinished : Modules.distinct s.finished = true
  all : ∀ src ∈ g, src.name ∈ s.started ∧ src.name ∈ s.finished
  normal : s.failed = false
  observed : s.checks ≠ []
  correct : ∀ b ∈ s.checks, b = true
  once : s.reports = [false]

theorem accepted_ok {g s} (ok : accepted g s = true) : Accepted g s := by
  simp only [accepted,closed,Bool.and_eq_true,Bool.not_eq_true',List.isEmpty_iff,
    decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨released,quiet⟩,handled⟩,done⟩,started⟩,finished⟩,all⟩,normal⟩,nonempty⟩,correct⟩,once⟩ := ok
  have each : ∀ src ∈ g, src.name ∈ s.started ∧ src.name ∈ s.finished := by
    intro src inside
    obtain ⟨x,y⟩ := (Bool.and_eq_true _ _).mp (all_checked all src inside)
    exact ⟨(includes_iff _ _).mp x,(includes_iff _ _).mp y⟩
  refine ⟨released,quiet,handled,delivered_ok done,started,finished,each,normal,?_,all_checked correct,once⟩
  intro empty
  rw [empty] at nonempty
  contradiction

-- No job is taken during this traversal. Every sibling is entered in
-- the order of the root's distinct requests.
inductive Launches (ctx : Context) : World → Graph → World → Prop where
  | done : Launches ctx s [] s
  | halt : s.failed = true → Launches ctx s (u :: us) s
  | next : s.failed = false → start ctx s u = some t → Launches ctx t us last →
      Launches ctx s (u :: us) last

theorem launched {ctx s group last} (ok : launch ctx s group = some last) :
    Launches ctx s group last := by
  induction group generalizing s with
  | nil => cases ok; exact .done
  | cons u us ih =>
    rw [launch] at ok
    cases failed : s.failed with
    | true => rw [failed] at ok; cases ok; exact .halt failed
    | false =>
      rw [failed] at ok
      obtain ⟨t,first,rest⟩ := Assign.bind_some_iff.mp ok
      exact .next failed first (ih rest)

theorem Launches.result {ctx s group last} (h : Launches ctx s group last) :
    launch ctx s group = some last := by
  induction h with
  | done => rfl
  | halt failed => rw [launch,failed]; rfl
  | next failed first _ ih =>
    rw [launch,failed]
    exact Assign.bind_some_iff.mpr ⟨_,first,ih⟩

def evaluate (root : Source) (others : Graph) : Option World := do
  let g := root :: others
  let ctx : Context := ⟨database g,root⟩
  guard (g.any Source.hasTLA)
  let .ready ← Modules.link ctx.db root.name | none
  let order ← arrange root others
  let start ← prepare ctx g order
  drive ctx 512 start

def check (input : List Modules.File) : Bool :=
  match Read.files input with
  | some (root :: others) => (evaluate root others).any (accepted (root :: others))
  | _ => false

-- Distinguish a supported failed assertion from an inability to parse,
-- link, resume or reach the required observation.
def probe (input : List Modules.File) : Option Bool := do
  let root :: others ← Read.files input | none
  let last ← evaluate root others
  if accepted (root :: others) last then return true
  guard (last.failed && last.checks.head? == some false && last.reports.isEmpty)
  return false

end JsProof.Test262.ModuleTree
