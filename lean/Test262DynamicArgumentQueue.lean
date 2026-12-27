import Test262DynamicArgumentOperand

/-!
Use the shared native promise store. An awaited string subscribes to a fulfilled capability. An awaited import subscribes while its request is pending. Both require a FIFO reaction before execution resumes. We assume the host completes each isolated module request after the calling job suspends and that there are no unrelated jobs.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicArgument
open Values
open Async (Outcome)

inductive Reaction where
  | resumeText
  | resumeNamespace
  | done
  deriving Repr, DecidableEq

abbrev Pool := Async.State Reaction

structure Machine where
  pool : Pool
  observer : Option Nat
  deriving Repr

def beginRun : Machine := ⟨({} : Pool).alloc,none⟩

-- asyncTest calls fn once. Only after the first suspension can it
-- attach the two handlers of then to the pending outer promise (id 0).
def attach (m : Machine) : Option Machine :=
  match m.observer with
  | some _ => some m
  | none => do
    let s ← m.pool.alloc.subscribe 0 .done
    return ⟨s,some m.pool.fresh⟩

theorem retain_observer (s : Pool) (id : Nat) :
    attach ⟨s,some id⟩ = some ⟨s,some id⟩ := rfl

def pop (m : Machine) (tag : Reaction) (r : Outcome) : Option Machine := do
  let (k,x) :: rest := m.pool.queue | none
  guard (decide (k = tag) && decide (x = r))
  return {m with pool := {m.pool with queue := rest}}

theorem popped {m tag r t} (ok : pop m tag r = some t) :
    m.pool.queue = (tag,r) :: t.pool.queue ∧
    t.pool.table = m.pool.table ∧ t.pool.fresh = m.pool.fresh ∧ t.observer = m.observer := by
  unfold pop at ok
  cases q : m.pool.queue with
  | nil => rw [q] at ok; cases ok
  | cons job more =>
    rw [q] at ok
    obtain ⟨k,x⟩ := job
    obtain ⟨_,same,ok⟩ := Objects.Assign.bind_some_iff.mp ok
    cases ok
    have eq := guard_ok same
    rw [Bool.and_eq_true] at eq
    cases of_decide_eq_true eq.1
    cases of_decide_eq_true eq.2
    exact ⟨rfl,rfl,rfl,rfl⟩

def textResult (v : Text) : Outcome := .fulfilled (.scalar (.text v))

def textJobs (s : Pool) (v : Text) : Option Pool := do
  let t ← s.alloc.settle s.fresh (textResult v)
  t.subscribe s.fresh .resumeText

theorem text_queued (s : Pool) (v : Text) :
    (textJobs s v).map Async.State.queue = some (s.queue ++ [(.resumeText,textResult v)]) := by
  unfold textJobs
  rw [Async.State.settle_pending s.allocated _ rfl]
  let t := s.alloc.notify s.fresh [] (textResult v)
  have fresh : t.lookup s.fresh = some (.settled (textResult v)) := s.alloc.put_here _ _
  change (t.subscribe s.fresh .resumeText).map _ = _
  rw [Async.State.subscribe_settled fresh]
  change some (s.queue ++ [] ++ _) = _
  rw [List.append_nil]

def operand (m : Machine) : Pending → Option (Operand × Machine)
  | .ready raw => some (raw,m)
  | .wait v => do
    let pending ← textJobs m.pool v
    let watching ← attach {m with pool := pending}
    let resumed ← pop watching .resumeText (textResult v)
    return (.text v,resumed)

theorem text_resumed {m v raw t} (ok : operand m (.wait v) = some (raw,t)) :
    raw = .text v ∧ ∃ pending watching,
      textJobs m.pool v = some pending ∧ attach {m with pool := pending} = some watching ∧
      watching.pool.queue = (.resumeText,textResult v) :: t.pool.queue := by
  rw [operand] at ok
  obtain ⟨pending,queued,ok⟩ := Objects.Assign.bind_some_iff.mp ok
  obtain ⟨watching,attached,ok⟩ := Objects.Assign.bind_some_iff.mp ok
  obtain ⟨_,resumed,ok⟩ := Objects.Assign.bind_some_iff.mp ok
  cases ok
  exact ⟨rfl,pending,watching,queued,attached,(popped resumed).1⟩

def allocate (m : Machine) : Machine := {m with pool := m.pool.alloc}

def waitFor (allocated : Machine) (id : Nat) : Option Machine := do
  let pending ← allocated.pool.subscribe id .resumeNamespace
  attach {allocated with pool := pending}

theorem wait_for_pending (m : Machine) :
    waitFor (allocate m) m.pool.fresh =
      attach {m with pool := m.pool.alloc.put m.pool.fresh (.pending [.resumeNamespace])} := by
  unfold waitFor allocate
  dsimp only
  rw [Async.State.subscribe_pending m.pool.allocated]
  rfl

def namespaceResult (id : Nat) : Outcome := .fulfilled (.object id)

def deliver (m : Machine) (id : Nat) : Option Machine := do
  let sent ← m.pool.settle id (namespaceResult id)
  pop {m with pool := sent} .resumeNamespace (namespaceResult id)

theorem received {m id t} (ok : deliver m id = some t) :
    ∃ sent, m.pool.settle id (namespaceResult id) = some sent ∧
      sent.queue = (.resumeNamespace,namespaceResult id) :: t.pool.queue ∧
      sent.table = t.pool.table := by
  unfold deliver at ok
  obtain ⟨sent,step,ok⟩ := Objects.Assign.bind_some_iff.mp ok
  exact ⟨sent,step,(popped ok).1,(popped ok).2.1.symm⟩

end JsProof.Test262.DynamicArgument
