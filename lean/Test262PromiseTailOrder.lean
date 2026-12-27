import Test262PromiseTailEvidence
import Test262Reflexivity

/-!
The six-job cleanup law covers both independent ways for the initial promise and the cleanup to settle, and every finite list of instanceof assertions. Before the second sibling executes, all effects of the selected callback are visible, including a fresh rejection when it threw.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseTail
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

def agrees : List InstanceCheck → Bool
  | [] => true
  | c :: rest => ((!c.derived) == c.expected) && agrees rest

theorem native_claims (s : State) (id : Nat) (known : s.core.constructorOf id = some .native)
    (xs : List InstanceCheck) : asserted s id xs = agrees xs := by
  induction xs with
  | nil => rfl
  | cons c tail ih =>
    rw [asserted,known,ih,agrees]
    rcases c with ⟨_|_,_|_⟩ <;> rfl

def entry (seed : Bool) : State := (File.cleanup seed false []).launch.getD {}

theorem initial_checkpoint (seed : Bool) :
    let t := entry seed
    t.core.constructorOf 1 = some .native ∧ t.visits = sourceVisits ∧
    t.world.tasks.lookup 1 = some (.pending []) ∧ t.world.tasks.unhandled = [] ∧
    t.world.host.reports = [] ∧ t.world.tasks.queue.map label = [.cleanup 1] := by
  cases seed <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem cleanup_launch (seed action : Bool) (xs : List InstanceCheck) :
    (File.cleanup seed action xs).launch =
      (if agrees xs then some (entry seed) else none) := by
  have split : (File.cleanup seed action xs).launch = (do
      guard (asserted (entry seed) 1 xs)
      return entry seed) := by cases seed <;> rfl
  rw [split,native_claims _ _ (initial_checkpoint seed).1]
  cases agrees xs <;> rfl

theorem cleanup_matrix (seed action : Bool) :
    (File.cleanup seed action []).verify false (seed || action) = true := by
  cases seed <;> cases action <;> kernel_rfl

theorem cleanup_exact (seed action : Bool) (xs : List InstanceCheck) :
    (File.cleanup seed action xs).verify false (seed || action) = agrees xs := by
  have base := cleanup_matrix seed action
  rw [File.verify,File.run,cleanup_launch] at base
  rw [File.verify,File.run,cleanup_launch]
  cases agrees xs
  · cases seed <;> cases action <;> rfl
  · exact base

theorem cleanup_visits {seed action d : Bool} {xs : List InstanceCheck} {t : State}
    (ok : (File.cleanup seed action xs).Result false d t) :
    t.visits = cleanupVisits ∧
    t.settled 1 = some (Async.outcome (seed || action) Async.undef) ∧
    t.world.tasks.unhandled = (if seed || action then [1] else []) := by
  have vs := congrArg Summary.visits ok.outcome
  have late := ok.checkpoint.2
  rw [← ok.reason] at late
  exact ⟨vs,ok.child,by cases seed <;> cases action <;> exact late⟩

def firstSibling (seed : Bool) (b : Siblings) : Option State := do
  let f := File.siblings seed b
  f.engine.step (← f.launch)

def siblingView (s : State) :=
  (s.counts,s.world.tasks.unhandled,s.world.host.reports,s.world.tasks.queue.map label)

def expectedView (op : Increment) : Counts × List Nat × List Async.Value × List Step :=
  ((Counts.mk 0 0).bump op.rejectedCounter, if op.abrupt then [1] else [],[],[.sibling 2])

theorem first_effect (seed : Bool) (b : Siblings) :
    (firstSibling seed b).map siblingView =
      some (expectedView (b.action (Async.outcome seed Async.undef))) := by
  rcases b with ⟨yes,no,ok,err⟩
  cases seed with
  | false => rcases yes with ⟨_,_|_⟩ <;> rfl
  | true => rcases no with ⟨_,_|_⟩ <;> rfl

theorem second_after_error {seed : Bool} {b : Siblings} {t : State}
    (ok : (File.siblings seed b).Result true true t) :
    let op := b.action (Async.outcome seed Async.undef)
    op.abrupt = true ∧ t.errors = [0] ∧ t.settled 1 = some (.rejected (.object 0)) ∧
      t.world.host.reports = [Async.undef] ∧ t.world.tasks.unhandled = [1] ∧
      t.counts = (Counts.mk 0 0).bump op.rejectedCounter := by
  have result := ok.child
  have reason := ok.reason
  have errors := congrArg Summary.errors ok.outcome
  have counts := congrArg Summary.counts ok.outcome
  change t.errors = (if (b.action (Async.outcome seed Async.undef)).abrupt then [0] else []) at errors
  rw [File.after] at reason result
  cases selected : (b.action (Async.outcome seed Async.undef)).abrupt with
  | false => rw [selected] at reason; cases reason
  | true =>
    rw [selected] at result errors
    exact ⟨selected,errors,result,ok.checkpoint.1,ok.checkpoint.2,counts⟩

end JsProof.Test262.PromiseTail
