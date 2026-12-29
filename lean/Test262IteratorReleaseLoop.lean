import Test262IteratorReleaseEvents

/-! Each loop body owns a new receiver and helper. No local binding,
result, or field write escapes to the next iteration. All operations
inside that body share its current heap. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorRelease
open Objects
open IteratorTrace (Memory)
open IteratorPlan (Apply)
open IteratorConsumer (beginHelper Began)
open IteratorProxyValue (home)

structure Block where
  before : Option Reading
  events : List Event
  deriving Repr, Lean.ToExpr

def initial (h : Memory) (i : ObjectId) : Option Reading → Bool
  | some r => inspect h i r
  | none => true

def run (spec : Spec) (cls : ObjectId) (h : Memory) (b : Block) (a : Apply) : Option State := do
  let (i,t) ← make h cls spec.finalizer
  guard (initial t i b.before)
  let arg ← IteratorLazy.argument a.arg
  let (j,u) ← beginHelper (context spec i a) a.method t i arg
  trace (hooks spec i a) i j ⟨u,none⟩ b.events

def Ran (spec : Spec) (cls : ObjectId) (h : Memory) (b : Block) (a : Apply) (z : State) :=
  ∃ i t arg j u, make h cls spec.finalizer = some (i,t) ∧
    (∀ r, b.before = some r → Inspected t i r) ∧
    IteratorLazy.argument a.arg = some arg ∧
    Began (context spec i a) a.method t i arg j u ∧
    Trace (hooks spec i a) i j ⟨u,none⟩ b.events z

theorem ran {spec cls h b a z} (ok : run spec cls h b a = some z) :
    Ran spec cls h b a z := by
  obtain ⟨⟨i,t⟩,made,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,seen,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨arg,read,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨j,u⟩,call,done⟩ := Assign.bind_some_iff.mp rest
  refine ⟨i,t,arg,j,u,made,?_,read,IteratorConsumer.began call,traced done⟩
  intro r eq
  rw [eq] at seen
  exact inspected (GeneratorMeta.guarded seen)

def loop (spec : Spec) (cls : ObjectId) (h : Memory) (b : Block) : List Apply → Bool
  | [] => true
  | a :: rest => (run spec cls h b a).isSome && loop spec cls h b rest

inductive Executions (spec : Spec) (cls : ObjectId) (h : Memory) (b : Block) :
    List Apply → Prop where
  | nil : Executions spec cls h b []
  | cons : Ran spec cls h b a z → Executions spec cls h b rest →
      Executions spec cls h b (a::rest)

theorem executions {spec cls h b actions} (ok : loop spec cls h b actions = true) :
    Executions spec cls h b actions := by
  induction actions with
  | nil => exact .nil
  | cons a rest ih =>
    obtain ⟨done,tail⟩ := Bool.and_eq_true_iff.mp ok
    cases got : run spec cls h b a with
    | none => rw [got] at done; cases done
    | some z => exact .cons (ran got) (ih tail)

structure Program where
  spec : Spec
  actions : List Apply
  blocks : List Block
  deriving Repr, Lean.ToExpr

def loops (p : Program) (cls : ObjectId) (h : Memory) : List Block → Bool
  | [] => true
  | b :: rest => loop p.spec cls h b p.actions && loops p cls h rest

inductive Loops (p : Program) (cls : ObjectId) (h : Memory) : List Block → Prop where
  | nil : Loops p cls h []
  | cons : Executions p.spec cls h b p.actions → Loops p cls h rest →
      Loops p cls h (b::rest)

theorem all_loops {p cls h bs} (ok : loops p cls h bs = true) : Loops p cls h bs := by
  induction bs with
  | nil => exact .nil
  | cons b rest ih =>
    obtain ⟨first,tail⟩ := Bool.and_eq_true_iff.mp ok
    exact .cons (executions first) (ih tail)

def check (p : Program) :=
  (IteratorLazy.declare home p.spec.finalizer.layout).any fun pair =>
    (IteratorLazy.methods pair.2 p.actions).any fun h => loops p pair.1 h p.blocks

def Verified (p : Program) :=
  ∃ cls t h, IteratorLazy.Declared home p.spec.finalizer.layout cls t ∧
    IteratorLazy.Methods t p.actions h ∧ Loops p cls h p.blocks

theorem verified {p} (ok : check p = true) : Verified p := by
  unfold check at ok
  cases decl : IteratorLazy.declare home p.spec.finalizer.layout with
  | none => rw [decl] at ok; cases ok
  | some x =>
    obtain ⟨cls,t⟩ := x
    rw [decl] at ok
    change (IteratorLazy.methods t p.actions).any (fun h => loops p cls h p.blocks) = true at ok
    cases arr : IteratorLazy.methods t p.actions with
    | none => rw [arr] at ok; cases ok
    | some h =>
      rw [arr] at ok
      exact ⟨cls,t,h,IteratorLazy.declared decl,IteratorLazy.prepared arr,all_loops ok⟩

end JsProof.Test262.IteratorRelease
