import Test262AsyncClassAllReactions

/-!
The nested client starts a detached chain from assertions(). Its first
jobs are already queued when the enclosing reaction adopts the promise
returned from Promise.resolve(assertions()). The two disjoint capability
tables share one FIFO. There is at most one outer job at a time. Its
position and payload in the shared queue are checked before it may run.
-/
set_option backward.match.sparseCases false
set_option Elab.async false

namespace JsProof.Test262.AsyncClassAll
open Values Classes

inductive Phase where
  | privateReturn | publicReturn | argument | unwrap | delegate
  | resolveElement (position : Nat)
  | compare | notify
  | outer (label : AsyncElements.Job)
  deriving Repr, DecidableEq

def Work.phase : Work → Phase
  | .privateReturn _ => .privateReturn
  | .publicReturn _ => .publicReturn
  | .argument .. => .argument
  | .unwrap .. => .unwrap
  | .delegate .. => .delegate
  | .resolveElement i _ => .resolveElement i
  | .compare => .compare
  | .notify => .notify
  | .outer label => .outer label

structure Machine where
  active : Batch
  outside : Option (AsyncElements.Queue Batch)

def attach (b : Batch) (s : AsyncElements.Queue Batch) : Option Machine :=
  match s.ledger.queue with
  | [] => if s.complete then some ⟨b,some s⟩ else none
  | [(job,r)] =>
    let queued := {b.ledger with queue := b.ledger.queue ++ [(.outer job,r)]}
    some ⟨b.store queued,some s⟩
  | _ => none

def resume (b : Batch) (outer : Option (AsyncElements.Queue Batch)) (label : AsyncElements.Job)
    (payload : Async.Outcome) : Option Machine := do
  let s ← outer
  let [(job,r)] := s.ledger.queue | none
  guard (job == label && r == payload)
  let next ← AsyncElements.advance (fun _ _ => none) s label
  attach b next

def service (expected : List Datum) (m : Machine) (task : Work) (r : Async.Outcome) :
    Option Machine := do
  match task with
  | .outer label => resume m.active m.outside label r
  | t =>
    let b ← perform m.outside.isSome expected m.active t r
    return {m with active := b}

def Machine.setJobs (m : Machine) (jobs : List (Async.Job Work)) : Machine :=
  { m with active := m.active.store {m.active.ledger with queue := jobs} }

def advance (expected : List Datum) (m : Machine) (label : Phase) : Option Machine := do
  let (task,r) :: rest := m.active.ledger.queue | none
  guard (task.phase == label)
  service expected (m.setJobs rest) task r

theorem advance_fifo {expected m label next} (ok : advance expected m label = some next) :
    ∃ task r rest, m.active.ledger.queue = (task,r)::rest ∧ task.phase = label ∧
      service expected (m.setJobs rest) task r = some next := by
  unfold advance at ok
  split at ok
  · rename_i task r rest head
    obtain ⟨same,done⟩ := AsyncElements.guardSome ok
    exact ⟨task,r,rest,head,beq_iff_eq.mp same,done⟩
  · cases ok

def drain (expected : List Datum) (m : Machine) : List Phase → Option Machine
  | [] => some m
  | label :: rest => advance expected m label >>= fun next => drain expected next rest

inductive Runs (expected : List Datum) : Machine → List Phase → Machine → Prop
  | done {m} : Runs expected m [] m
  | next {m label after rest final} :
      advance expected m label = some after → Runs expected after rest final →
      Runs expected m (label :: rest) final

theorem drain_iff (expected : List Datum) (m : Machine) (phases : List Phase) (final : Machine) :
    drain expected m phases = some final ↔ Runs expected m phases final := by
  induction phases generalizing m with
  | nil =>
    constructor
    · intro eq; cases Option.some.inj eq; exact .done
    · intro ok; cases ok; rfl
  | cons phase rest ih =>
    rw [drain]
    constructor
    · intro run
      obtain ⟨next,step,done⟩ := AsyncElements.bindSome run
      exact .next step ((ih _).mp done)
    · intro ok
      cases ok with
      | next ran tail =>
        rw [ran]
        exact (ih _).mpr tail

theorem Runs.append {expected start pre post last}
    (ok : Runs expected start (pre ++ post) last) :
    ∃ mid, Runs expected start pre mid ∧ Runs expected mid post last := by
  induction pre generalizing start with
  | nil => exact ⟨_,.done,ok⟩
  | cons phase tail ih =>
    cases ok with
    | next step rest =>
      obtain ⟨mid,before,after⟩ := ih rest
      exact ⟨mid,.next step before,after⟩

def between (nested : Bool) (j : AsyncElements.Job) : List Phase :=
  if nested then [.outer j] else []

def waves (kind : Flavor) (nested : Bool) (n : Nat) : List Phase :=
  let one := between nested .thenable
  let two := between nested .forward
  let three := between nested .report
  let indices := (List.range n).map Phase.resolveElement
  match kind with
  | .method =>
    List.replicate n Phase.privateReturn ++ one ++ List.replicate n Phase.publicReturn ++
      two ++ indices ++ three
  | .generator =>
    List.replicate n Phase.argument ++ one ++ List.replicate n Phase.unwrap ++ two ++
      List.replicate n Phase.delegate ++ three ++ indices

def plan (kind : Flavor) (nested : Bool) (n : Nat) := waves kind nested n ++ [.compare,.notify]

def Machine.complete (m : Machine) : Bool :=
  let p := m.active.ledger
  m.active.checked == some true && m.active.reported == some true && p.queue.isEmpty &&
    p.unhandled.isEmpty && m.outside.all AsyncElements.Queue.complete &&
    (List.range p.fresh).all (fun i =>
      match p.lookup i with
      | some (.settled (.fulfilled _)) => true
      | _ => false)

end JsProof.Test262.AsyncClassAll

/-!
Calls in the detached client are issued synchronously in the outer
inspection job. The child heap at that point is the one supplied by the
completed outer invocation. Later outer jobs are just native settlement
and host notification and do not write any class objects.
-/
set_option backward.match.sparseCases false
set_option Elab.async false

namespace JsProof.Test262.AsyncClassAll
open Values Classes
open Classes.PrivateGenerator (World Table)

def Client.nestedChain : Client → Bool
  | .nested .. => true
  | .direct .. => false

def Program.order (p : Program) := plan p.kind p.observer.nestedChain p.requests.length

def Program.assertions (p : Program) (table : Table) (expected value : Datum) (b : Batch) :
    Option Batch := do
  guard (Harness.same value expected)
  begin p.kind table p.requests b.heap

def Program.react (p : Program) (table : Table) (gen : Bool) (expected : Datum)
    (r : AsyncElements.Return) : Option Machine := do
  let first ← AsyncElements.launch gen r.value ({heap := r.now} : Batch) {heap := r.whenReady}
  let inspect ← if gen then AsyncElements.advance (p.assertions table expected) first .awaitReturn
    else some first
  let started ← AsyncElements.advance (p.assertions table expected) inspect .inspect
  attach started.heap started

def Program.initialize (p : Program) (w : World) : Option Machine := do
  match p.observer with
  | .direct checks =>
    let (_,h) ← Fields.execute [] w.heap checks
    let child ← begin p.kind w.table p.requests h
    return ⟨child,none⟩
  | .nested e expected =>
    let seen ← WithProperties.execute (applyCode 12) w.heap e.setup.tail
    let restored ← e.restore seen
    let r ← e.enter (applyCode 12) restored
    p.react w.table e.generator expected r

def Program.start (p : Program) : Option Machine := do
  let w ← instantiate p.kind p.subject
  p.initialize w

def Program.run (p : Program) : Option Machine := do
  let initial ← p.start
  drain p.expected initial p.order

def Program.check (p : Program) : Bool := p.run.any Machine.complete

end JsProof.Test262.AsyncClassAll
