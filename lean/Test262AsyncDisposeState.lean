import Test262AsyncDisposeRealm

/-!
One object allocation and one fresh promise identity per capability.
The projection tracks registration and settlement in the common FIFO.
All promises here are native promises with unmodified constructors.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AsyncDispose
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Assignment.Closing (Hooks returnKey)
open GeneratorMeta (Probe ascii)
open ArrayCallback (argumentRecord argument_length indexValue)

inductive Plan where
  | absent
  | method (done : Bool)
  | getter
  | thrown
  | rejected
  deriving Repr, Lean.ToExpr, DecidableEq

def Plan.receiver : Plan → ObjectId
  | .absent => shared
  | _ => (realm true).nodes.length

def Plan.raises : Plan → Bool
  | .absent | .method .. => false
  | _ => true

inductive Reaction where
  | unwrap (dispose : Nat)
  | forward (target unused : Nat)
  | checkError (checked : Nat)
  | install (src target : Nat)
  | resume (main : Nat)
  | done (unused : Nat)
  deriving Repr, DecidableEq

abbrev Tasks := Async.State Reaction

structure Cap where
  address : ObjectId
  promise : Nat
  deriving Repr, DecidableEq

structure Data where
  tasks : Tasks := {}
  native : List Cap := []
  calls : List (ObjectId × V × List V) := []
  called : Bool := false
  arguments : V := num 0
  count : Nat := 0
  reason : Option ObjectId := none
  deliveries : List (Async.Job Reaction) := []
  assertions : List V := []
  approvals : List ObjectId := []
  reports : List (List V) := []

abbrev World := Heap Data

def empty : World := ⟨(realm true).nodes,{}⟩

/-- The enclosing async function owns a capability before it creates
its local receiver. Only the promise identity is used by the harness. -/
def entered : World := {empty with extra:={tasks:=({} : Tasks).alloc}}

def Plan.atSetup : Plan → Tasks
  | .method _ => ({} : Tasks).alloc
  | _ => {}

def setup : Plan → Option World
  | .absent => some empty
  | .method _ => do
    let (owner,h) := entered.allocate {prototype := some shared}
    let (.normal true,t) ← Objects.set noCall h owner returnKey (.object returnFn) (.object owner)
      h.nodes.length | none
    return t
  | .getter => some (empty.allocate (ordinary.put returnKey
      (.accessor (some returnFn) none true true))).2
  | .thrown | .rejected => some (empty.allocate (ordinary.put returnKey
      (.fresh (.object returnFn)))).2

def withTasks (h : World) (s : Tasks) : World := {h with extra:={h.extra with tasks:=s}}

def promiseObject : Object := {prototype := some promiseProto}

def allocate (h : World) : Cap × World :=
  let (i,t) := h.allocate promiseObject
  let cap : Cap := ⟨i,t.extra.tasks.fresh⟩
  (cap,{t with extra:={t.extra with tasks:=t.extra.tasks.alloc,native:=cap::t.extra.native}})

def native (h : World) (i : ObjectId) : Option Nat :=
  (h.extra.native.find? fun c => decide (c.address = i)).map Cap.promise

def settle (h : World) (id : Nat) (out : Async.Outcome) : Option World := do
  return withTasks h (← h.extra.tasks.settle id out)

def subscribe (h : World) (id : Nat) (k : Reaction) : Option World := do
  return withTasks h (← h.extra.tasks.subscribe id k)

def success := Async.Outcome.fulfilled (.scalar .undef)

def settleNew (h : World) (out : Async.Outcome) : Option (Cap × World) := do
  let (c,t) := allocate h
  return (c,← settle t c.promise out)

def idle (h : World) (c : Cap) (out : Async.Outcome) :=
  match h.extra.tasks.lookup c.promise with
  | some (.settled v) => decide (out = v)
  | _ => false

theorem fresh (h : World) :
    let (c,t) := allocate h
    h.node c.address = none ∧ t.node c.address = some promiseObject ∧
    native t c.address = some c.promise ∧ t.extra.tasks.lookup c.promise = some (.pending []) := by
  refine ⟨Heap.allocate_fresh h promiseObject,Heap.node_allocate h promiseObject,?_,
    h.extra.tasks.allocated⟩
  change ((List.find? _ (⟨h.nodes.length,h.extra.tasks.fresh⟩::h.extra.native)).map Cap.promise) = _
  rw [List.find?_cons]
  dsimp only
  rw [decide_eq_true rfl];rfl

theorem idle_iff {h c r} : idle h c r = true ↔ h.extra.tasks.lookup c.promise = some (.settled r) := by
  rw [idle]
  cases h.extra.tasks.lookup c.promise with
  | none => constructor <;> intro bad <;> cases bad
  | some p =>
    cases p with
    | pending => constructor <;> intro bad <;> cases bad
    | settled v =>
      constructor
      · intro eq;cases of_decide_eq_true eq;rfl
      · intro eq;cases eq;exact decide_eq_true rfl

theorem prepared (p : Plan) :
    ∃ h, setup p = some h ∧ h.extra.tasks = p.atSetup ∧
      method h (if p.raises then shared else p.receiver) = some disposeFn := by
  cases p <;> exact ⟨_,rfl,rfl,rfl⟩

theorem assigned (done : Bool) (h : World) (ok : setup (.method done) = some h) :
    let (i,t) := entered.allocate {prototype := some shared}
    Objects.Set noCall t i returnKey (.object returnFn) (.object i) t.nodes.length (.normal true,h) := by
  cases ok
  exact Objects.set_iff.mpr rfl

end JsProof.Test262.AsyncDispose
