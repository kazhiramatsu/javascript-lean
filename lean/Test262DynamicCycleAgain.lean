import Test262DynamicCycleEvaluate

/-!
Observe the subsequent import of an already successful member C. The new top-level capability belongs to B and rejects with the same stored reason. The new import promise is distinct from the first. Repeating evaluation of any member of the cycle subsequently reuses B's top-level capability.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicCycle
open Objects.Assign (bind_some_iff)
open ModuleDynamic (returned)

def request (s : State) (v : Vertex) : Option State := do
  return {s with tasks := ← s.tasks.alloc.subscribe s.tasks.fresh (.caught v)}

def forward (s : State) (top target : Nat) : Option State := do
  return {s with tasks := ← s.tasks.subscribe top (.publish target)}

def second (e : Edition) (s : State) : Option (State × Async.Value) := do
  let t ← request s .c
  let (id,u) ← evaluate e t .c
  let v ← forward u id s.tasks.fresh
  let w ← step plan 0 v
  consume .c w

def added (id : Nat) : State :=
  let s := caught id
  {s with tasks := {
    fresh := 9,table := [(8,.pending [.caught .c]),(8,.pending [])] ++ s.tasks.table}}

def replayed (id : Nat) : State :=
  let s := added id
  {s with
    cells := {s.cells with b := {s.cells.b with capability := some 9}},
    tasks := {
      fresh := 10,table := [(9,.settled (rejected id)),(9,.pending [])] ++ s.tasks.table,
      unhandled := [9]}}

def subscribed (id : Nat) : State :=
  let s := replayed id
  {s with tasks := {s.tasks with unhandled := [],queue := [(.publish 8,rejected id)]}}

def notified (id : Nat) := settled (subscribed id) 8 (.caught .c) (rejected id)

def finalState (id : Nat) : State :=
  let s := notified id
  {s with tasks := {s.tasks with queue := []}}

structure Reentered (e : Edition) (id : Nat) : Prop where
  previous : Stopped id (caught id)
  issue : request (caught id) .c = some (added id)
  redirectToB : redirect e (added id) .c = some .b
  fresh : evaluate e (added id) .c = some (9,replayed id)
  stored : (replayed id).tasks.lookup 9 = some (.settled (rejected id))
  transient : (replayed id).tasks.unhandled = [9]
  next : forward (replayed id) 9 8 = some (subscribed id)
  relay : (subscribed id).tasks.queue = [(.publish 8,rejected id)]
  forwarded : step plan 0 (subscribed id) = some (notified id)
  job : (notified id).tasks.queue = [(.caught .c,rejected id)]
  reply : consume .c (notified id) = some (finalState id,.object id)
  last : (finalState id).tasks.lookup 8 = some (.settled (rejected id))
  first : (finalState id).tasks.lookup 0 = some (.settled (rejected id))
  finished : (finalState id).tasks.queue = [] ∧ (finalState id).tasks.unhandled = []
  noReplay : (finalState id).started = [.a,.c,.b]
  empty : ((finalState id).cell .c).failure = none
  cache : ∀ v, ((finalState id).cell v).root = some .b →
    evaluate e (finalState id) v = some (9,finalState id)

theorem reentered (e : Edition) (id : Nat) : Reentered e id := by
  have target : redirect e (added id) .c = some .b := has_root rfl rfl e
  have new : evaluate e (added id) .c = some (9,replayed id) := by rw [evaluate,target];rfl
  refine ⟨stopped _,rfl,target,new,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    ⟨rfl,rfl⟩,rfl,rfl,?_⟩
  intro v root
  have done : ((finalState id).cell v).status = .done := by cases v <;> rfl
  rw [evaluate,has_root done root e]
  exact cached (s := finalState id) (root := .b) (id := 9) rfl rfl

theorem returns_same (e : Edition) (id : Nat) :
    second e (caught id) = some (finalState id,.object id) := by
  have h := reentered e id
  unfold second
  refine bind_some_iff.mpr ⟨_,h.issue,?_⟩
  refine bind_some_iff.mpr ⟨_,h.fresh,?_⟩
  refine bind_some_iff.mpr ⟨_,h.next,?_⟩
  exact bind_some_iff.mpr ⟨_,h.forwarded,h.reply⟩

-- Counterfactual control. Reading C's own completion instead of the
-- root would incorrectly resolve the inner evaluation promise.
theorem bypass (id : Nat) :
    ∃ t, evaluateRoot (added id) .c = some (9,t) ∧
      t.tasks.lookup 9 = some (.settled returned) ∧
      (replayed id).tasks.lookup 9 ≠ t.tasks.lookup 9 := by
  refine ⟨_,rfl,rfl,?_⟩
  change some (.settled (rejected id) : Async.Promise Job) ≠ some (.settled returned)
  intro same
  cases same

end JsProof.Test262.DynamicCycle
