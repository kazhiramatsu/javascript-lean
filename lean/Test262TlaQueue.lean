import Test262AsyncPromise

/-!
ECMA-262 §§16.2.1.7.3.2, 27.2, 27.7.5.3. These isolated modules have no
concurrent jobs. Reuse the async Script promise table and reaction queue.
The projected trace records the reactions actually consumed in FIFO order.
Each evaluation failure is distinct from an unsupported transition.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ModuleAwait

inductive Turn where
  | expression
  | unwrap
  | next
  | close
  | moduleDone
  deriving DecidableEq, Repr

abbrev Queue := Async.State Turn
abbrev Job := Async.Job Turn

structure Clock where
  engine : Queue := {}
  reverse : List Job := []
  deriving Repr

def Clock.history (c : Clock) := c.reverse.reverse

-- A native promise uses its existing slot. No user-defined constructors,
-- then properties or Promise species are accessible in this fragment.
def issued (s : Queue) (r : Async.Outcome) : Option (Nat × Queue) := do
  let s' ← s.alloc.settle s.fresh r
  return (s.fresh,s')

def resolve (s : Queue) : Async.Value → Option (Nat × Queue)
  | .promise id => some (id,s)
  | v => issued s (.fulfilled v)

def suspend (c : Clock) (k : Turn) (input : Async.Value) : Option Clock := do
  guard c.engine.queue.isEmpty
  let (id,s) ← resolve c.engine input
  let engine ← s.subscribe id k
  return { c with engine }

-- Suspension registers a job. Only the matching reaction may resume
-- evaluation. An outstanding dependency or a competing job is unsupported.
def resume (c : Clock) (k : Turn) : Option (Async.Outcome × Clock) := do
  let [(actual,r)] := c.engine.queue | none
  guard (actual = k)
  return (r,⟨{c.engine with queue := []},(actual,r)::c.reverse⟩)

def wait (c : Clock) (k : Turn) (input : Async.Value) :
    Option (Async.Outcome × Clock) := do
  let parked ← suspend c k input
  resume parked k

def nested (c : Clock) (v : Async.Value) : Nat → Option (Async.Outcome × Clock)
  | 0 => some (.fulfilled v,c)
  | n+1 => do
    let (r,c') ← wait c .expression v
    match r with
    | .fulfilled u => nested c' u n
    | .rejected _ => return (r,c')

-- A Source Text Module with HasTLA has one async execution capability.
-- Slot zero is its promise. Its observer is installed before the body.
def beginModule : Option Clock := do
  let empty : Queue := {}
  let engine ← empty.alloc.subscribe 0 .moduleDone
  return {engine}

def complete (c : Clock) (r : Async.Outcome) : Option (Async.Outcome × Clock) := do
  guard c.engine.queue.isEmpty
  let engine ← c.engine.settle 0 r
  let (delivered,last) ← resume {c with engine} .moduleDone
  guard last.engine.unhandled.isEmpty
  return (delivered,last)

def clean (c : Clock) : Prop := c.engine.queue = [] ∧ c.engine.unhandled = []

theorem resolve_promise (s : Queue) (id : Nat) :
    resolve s (.promise id) = some (id,s) := rfl

theorem issued_settled (s : Queue) (r : Async.Outcome) (ok : r.supported = true) :
    issued s r = some (s.fresh,s.alloc.notify s.fresh [] r) := by
  unfold issued
  rw [Async.State.settle_pending (s.allocated) r ok]
  rfl

theorem issued_lookup (s : Queue) (r : Async.Outcome) :
    (s.alloc.notify s.fresh [] r).lookup s.fresh = some (.settled r) :=
  s.alloc.put_here _ _

theorem suspend_native (c : Clock) (k : Turn) (id : Nat) (r : Async.Outcome)
    (idle : c.engine.queue = []) (settled : c.engine.lookup id = some (.settled r)) :
    suspend c k (.promise id) = some
      ⟨{c.engine with queue := [(k,r)], unhandled := c.engine.unhandled.erase id},c.reverse⟩ := by
  unfold suspend
  rw [idle,resolve_promise]
  change (c.engine.subscribe id k >>= fun engine => some {c with engine}) = _
  rw [Async.State.subscribe_settled settled k,idle]
  rfl

theorem resume_exact (c : Clock) (k : Turn) (r : Async.Outcome)
    (ready : c.engine.queue = [(k,r)]) :
    resume c k = some (r,⟨{c.engine with queue := []},(k,r)::c.reverse⟩) := by
  unfold resume
  rw [ready]
  simp [guard]

theorem pending_cannot_resume (s : Queue) (ks : List Turn) (id : Nat) (k : Turn)
    (idle : s.queue = []) (pending : s.lookup id = some (.pending ks)) (trace : List Job) :
    wait ⟨s,trace⟩ k (.promise id) = none := by
  unfold wait suspend
  rw [show (Clock.mk s trace).engine.queue = [] from idle]
  change ((s.subscribe id k >>= fun engine => some (Clock.mk engine trace)) >>=
    fun c => resume c k) = none
  rw [Async.State.subscribe_pending pending k]
  change resume ⟨s.put id (.pending (ks ++ [k])),trace⟩ k = _
  have eq : (s.put id (.pending (ks ++ [k]))).queue = [] := idle
  unfold resume
  rw [show (Clock.mk (s.put id (.pending (ks ++ [k]))) trace).engine.queue = [] from eq]

end JsProof.Test262.ModuleAwait
