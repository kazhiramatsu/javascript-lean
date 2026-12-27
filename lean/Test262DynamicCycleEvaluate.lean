import Test262DynamicCycleFirst

/-!
Evaluate on an already completed module. The edition-16 route and current draft agree whenever the requested record has a cycle root. A synchronous failure before recording any root is a separate boundary. Cache hits return the prior promise, and a miss installs a fresh capability on the root without rerunning any module body.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicCycle
open ModuleDynamic (returned)
open Objects.Assign (bind_some_iff)

inductive Edition where
  | es2025 | draft
  deriving Repr, DecidableEq

-- Evaluate step 3, restricted to subsequent requests after all jobs
-- have drained. Edition 16 relies on a nonempty root in this branch.
def redirect (edition : Edition) (s : State) (v : Vertex) : Option Vertex := do
  let c := s.cell v
  guard (c.status = .done)
  match c.root with
  | some root => some root
  | none => do
    guard (edition = .draft)
    guard c.failure.isSome
    pure v

def answer (c : Cell) : Async.Outcome :=
  match c.failure with
  | none => returned
  | some id => rejected id

-- The root is already evaluated, so InnerModuleEvaluation immediately
-- returns the stored completion. Installation precedes its use.
def evaluateRoot (s : State) (root : Vertex) : Option (Nat × State) := do
  let c := s.cell root
  guard (c.status = .done)
  match c.capability with
  | some id => pure (id,s)
  | none => do
    let id := s.tasks.fresh
    let t := s.put root {c with capability := some id}
    let e ← t.tasks.alloc.settle id (answer c)
    return (id,{t with tasks := e})

def evaluate (edition : Edition) (s : State) (v : Vertex) :=
  redirect edition s v >>= evaluateRoot s

theorem has_root {s v root} (done : (State.cell s v).status = .done)
    (target : (s.cell v).root = some root) (e : Edition) : redirect e s v = some root := by
  unfold redirect
  dsimp only
  rw [done,target];rfl

theorem editions {s v root} (done : (State.cell s v).status = .done)
    (target : (s.cell v).root = some root) :
    evaluate .es2025 s v = evaluate .draft s v := by
  rw [evaluate,evaluate,has_root done target,has_root done target]

theorem no_root {s v reason} (done : (State.cell s v).status = .done)
    (noneHere : (s.cell v).root = none) (failed : (s.cell v).failure = some reason) :
    evaluate .es2025 s v = none ∧ evaluate .draft s v = evaluateRoot s v := by
  unfold evaluate redirect
  dsimp only
  rw [done,noneHere,failed]
  exact ⟨rfl,rfl⟩

theorem cached {s root id} (done : (State.cell s root).status = .done)
    (has : (s.cell root).capability = some id) :
    evaluateRoot s root = some (id,s) := by
  unfold evaluateRoot
  dsimp only
  rw [done,has];rfl

theorem installs {s root} (done : (State.cell s root).status = .done)
    (missing : (s.cell root).capability = none) :
    ∃ t, evaluateRoot s root = some (s.tasks.fresh,t) ∧
      (t.cell root).capability = some s.tasks.fresh ∧
      (t.cell root).failure = (s.cell root).failure ∧
      t.tasks.lookup s.tasks.fresh = some (.settled (answer (s.cell root))) ∧
      (∀ i, i < s.tasks.fresh → t.tasks.lookup i = s.tasks.lookup i) ∧
      (∀ w, w ≠ root → t.cell w = s.cell w) := by
  let c := s.cell root
  let id := s.tasks.fresh
  let t := s.put root {c with capability := some id}
  let e := s.tasks.alloc.notify id [] (answer c)
  have settles : s.tasks.alloc.settle id (answer c) = some e := by
    apply Async.State.settle_pending s.tasks.allocated
    unfold answer; split <;> rfl
  have updated : t.cell root = {c with capability := some id} := Table.here _ _ _
  have saved := congrArg Cell.capability updated
  have same := congrArg Cell.failure updated
  refine ⟨{t with tasks := e},?_,saved,same,
    s.tasks.alloc.put_here _ _,?_,?_⟩
  · unfold evaluateRoot
    dsimp only
    refine bind_some_iff.mpr ⟨(),by rw [done];rfl,?_⟩
    split
    · next someId eq => rw [missing] at eq; cases eq
    · exact bind_some_iff.mpr ⟨_,settles,rfl⟩
  · intro i lt
    exact (s.tasks.alloc.notify_preserves _ _ _ _ (Nat.ne_of_gt lt)).trans
      (s.tasks.alloc_preserves i lt)
  · intro w ne
    exact Table.other _ (Ne.symm ne) _

end JsProof.Test262.DynamicCycle
