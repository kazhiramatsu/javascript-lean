import Test262IteratorQuotaSequence

/-! Each request is checked on the heap from the previous assertion.
Reassigning the iterator variables launches a second plan on that heap.
The expected array is materialized independently of the input values. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorQuota
open Objects Values
open IteratorPlan (staticRead static_get)
open IteratorTrace (Memory)
open IteratorConsumer (beginHelper Began began)
open GeneratorMeta (V guarded)
open IteratorClosure (on closedKey)
open IteratorFrom (ObjectResult)

inductive Command where
  | fields (goal : ObjectResult)
  | every (items : List Nat)
  | drain (v : Datum)
  | counter (n : Nat)
  | closed (b : Bool)
  deriving Repr, Lean.ToExpr

structure Job where
  plan : Plan
  commands : List Command
  deriving Repr, Lean.ToExpr

structure Program where
  first : Job
  second : Option Job
  deriving Repr, Lean.ToExpr

def values (xs : List Nat) : List V := (stream xs).map Objects.Value.primitive

def step (p : Plan) (i j : ObjectId) (h : Memory) : Command → Option Memory
  | .fields v => observe (hooks p i) j h v
  | .every xs => do
    let t ← IteratorLazy.select h (values xs)
    each (hooks p i) j t (stream xs)
  | .drain x => drain (hooks p i) j x h
  | .counter n => do
    guard (decide (staticRead h i counterKey = some (number n)))
    return h
  | .closed b => do
    guard (decide (staticRead h i closedKey = some (on b)))
    return h

inductive Checked (p : Plan) (i j : ObjectId) (h : Memory) : Command → Memory → Prop where
  | fields : Observed (hooks p i) j h v t → Checked p i j h (.fields v) t
  | every : IteratorLazy.Selected h (values xs) t → Each (hooks p i) j t (stream xs) u →
      Checked p i j h (.every xs) u
  | drain : Drained (hooks p i) j x h t → Checked p i j h (.drain x) t
  | counter : Read h i counterKey (number n) → Checked p i j h (.counter n) h
  | closed : Read h i closedKey (on b) → Checked p i j h (.closed b) h

theorem checked {p i j h c t} (ok : step p i j h c = some t) : Checked p i j h c t := by
  cases c with
  | fields => exact .fields (observed ok)
  | every =>
    rw [step] at ok
    obtain ⟨_,ts,rest⟩ := Assign.bind_some_iff.mp ok
    exact .every (IteratorLazy.selected ts) (each_ok rest)
  | drain => exact .drain (drained ok)
  | counter =>
    rw [step] at ok
    obtain ⟨_,seen,done⟩ := Assign.bind_some_iff.mp ok
    cases done
    exact .counter (static_get (of_decide_eq_true (guarded seen)))
  | closed =>
    rw [step] at ok
    obtain ⟨_,seen,done⟩ := Assign.bind_some_iff.mp ok
    cases done
    exact .closed (static_get (of_decide_eq_true (guarded seen)))

def walkCommands (p : Plan) (i j : ObjectId) (h : Memory) : List Command → Option Memory
  | [] => some h
  | c :: cs => do
    let t ← step p i j h c
    walkCommands p i j t cs

inductive Steps (p : Plan) (i j : ObjectId) : Memory → List Command → Memory → Prop where
  | stop : Steps p i j h [] h
  | more : Checked p i j h c t → Steps p i j t cs u → Steps p i j h (c::cs) u

theorem steps {p i j h cs u} (ok : walkCommands p i j h cs = some u) : Steps p i j h cs u := by
  induction cs generalizing h with
  | nil => cases ok; exact .stop
  | cons c cs ih =>
    rw [walkCommands] at ok
    obtain ⟨_,step,rest⟩ := Assign.bind_some_iff.mp ok
    exact .more (checked step) (ih rest)

def run (h : Memory) (a : Job) : Option Memory := do
  let (i,t) ← setup h a.plan.input
  let (j,u) ← beginHelper (context a.plan i) a.plan.op.method t i a.plan.op.argument
  walkCommands a.plan i j u a.commands

def Ran (h : Memory) (a : Job) (z : Memory) :=
  ∃ i t j u, Prepared h a.plan.input i t ∧
    Began (context a.plan i) a.plan.op.method t i a.plan.op.argument j u ∧
    Steps a.plan i j u a.commands z

theorem ran {h a z} (ok : run h a = some z) : Ran h a z := by
  unfold run at ok
  obtain ⟨⟨i,t⟩,made,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨j,u⟩,started,rest⟩ := Assign.bind_some_iff.mp rest
  exact ⟨i,t,j,u,prepared made,began started,steps rest⟩

def resume (h : Memory) : Option Job → Option Memory
  | none => some h
  | some a => run h a

def Resumed (h : Memory) : Option Job → Memory → Prop
  | none,z => h = z
  | some a,z => Ran h a z

def execute (p : Program) : Option Memory := do
  let t ← run IteratorClosure.realm p.first
  resume t p.second

def check (p : Program) : Bool := (execute p).isSome

def Verified (p : Program) := ∃ t u,
  Ran IteratorClosure.realm p.first t ∧ Resumed t p.second u

theorem verified {p} (ok : check p = true) : Verified p := by
  unfold check at ok
  cases eq : execute p with
  | none => rw [eq] at ok; cases ok
  | some u =>
    unfold execute at eq
    obtain ⟨t,first,tail⟩ := Assign.bind_some_iff.mp eq
    refine ⟨t,u,ran first,?_⟩
    cases b : p.second with
    | none => rw [b] at tail; exact Option.some.inj tail
    | some a => rw [b] at tail; exact ran tail

end JsProof.Test262.IteratorQuota
