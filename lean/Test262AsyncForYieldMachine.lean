import Test262AsyncForYieldPromise

/-!
Immediate effects happen within a job. Suspension and completion are
separate transitions. The outer array exhausts on normal completion and
closes asynchronously on a return or throw from an active assignment.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncForYield
open AsyncForWrite (Input)
open Async (Outcome unitResult)

inductive Phase where
  | waiting
  | preparing (head : First)
  | delivered (head : First)
  | awaiting (call : Invocation)
  | finishing (last : Last)
  | settled (last : Last)
  | observed (obs : Summary)
  | reported (obs : Summary)

abbrev Transition := Option (Phase × List Op)

def enter (strict : Bool) (p : Program) (x : Input) (fresh : Nat) : Transition := do
  let h ← beginHead strict p x
  let ops := if h.done then adapter fresh false x.value
    else awaitValue fresh unitResult .publish
  return (.preparing h,ops)

def next (strict : Bool) (p : Program) (x : Input) (first : First)
    (id dest : Nat) : Transition := do
  let call ← invoke p first id
  match p.request with
  | .next v =>
    let last ← resumeNext strict p call v
    match last.route with
    | .exhausted => return (.finishing last, nested id (id+3) dest (adapter (id+1) false x.value))
    | .closing => return (.finishing last, nested id (id+2) dest (awaitClose (id+1)))
    | .completed => none
  | .returning =>
    return (.awaiting call,nested id (id+2) dest (awaitValue (id+1) unitResult .returning))

def leave (call : Invocation) (fresh : Nat) : Transition := do
  let last ← resumeReturn call
  match last.route with
  | .closing => return (.finishing last,awaitClose fresh)
  | .completed => return (.settled last,secondReply last)
  | .exhausted => none

def dispatch (strict : Bool) (p : Program) (x : Input) (fresh : Nat) :
    Phase → Job → Transition
  | ph,(.unwrap id item,r) => do
    guard (r = wrapped x.value item)
    return (ph,[.settle id (ready id)])
  | ph,(.caught child,r) => do
    guard (r = unitResult)
    return (ph,[.settle child unitResult])
  | .waiting,(.resume id true,r) => do
    guard (r = ready id)
    enter strict p x fresh
  | .preparing h,(.resume id false,r) => do
    guard (h.done = true ∧ r = ready id)
    return (.delivered h,[.settle 0 (ready 0)])
  | .preparing h,(.publish,r) => do
    guard (h.done = false ∧ r = unitResult)
    return (.delivered h,[.settle 0 (ready 0)])
  | .delivered h,(.first child,r) => do
    guard (r = ready 0)
    next strict p x h fresh child
  | .awaiting call,(.returning,r) => do
    guard (r = unitResult)
    leave call fresh
  | .finishing last,(.resume id false,r) => do
    guard (last.route = .exhausted ∧ r = ready id)
    return (.settled last,secondReply last)
  | .finishing last,(.closed id,r) => do
    guard (last.route = .closing ∧ r = ready id)
    return (.settled last,secondReply last)
  | .settled last,(.second child,r) => do
    guard (r = reply last.call.id last.result)
    let obs ← inspect p last
    return (.observed obs,[.settle child unitResult])
  | .observed obs,(.done child,r) => do
    guard (r = unitResult)
    return (.reported obs,[.settle child unitResult])
  | _,_ => none

structure World where
  input : Input
  tasks : Tasks
  phase : Phase := .waiting
  host : Async.Runtime := {}

def launch (strict : Bool) (p : Program) : Option World := do
  let x ← AsyncForWrite.initial p.base strict false
  return {input := x, tasks := ← issue {} (start p x)}

def pop (s : World) : World :=
  {s with tasks := {s.tasks with queue := s.tasks.queue.tail}}

def notify (host : Async.Runtime) : Tag → Async.Runtime
  | .done _ => host.report Async.undef
  | _ => host

def handle (strict : Bool) (p : Program) (s : World) (j : Job) : Option World := do
  let (phase,ops) ← dispatch strict p s.input s.tasks.fresh s.phase j
  let tasks ← issue s.tasks ops
  return {s with phase, tasks, host := notify s.host j.1}

def engine (strict : Bool) (p : Program) : Reactions.Engine World Job :=
  ⟨fun s => s.tasks.queue,pop,handle strict p⟩

def Program.run (p : Program) (strict : Bool) (budget : Nat) : Option World := do
  (engine strict p).run (← launch strict p) budget

def stored (tasks : Tasks) (id : Nat) (r : Outcome) : Bool :=
  match tasks.lookup id with
  | some (.settled result) => decide (result = r)
  | _ => false

theorem stored_iff {tasks id r} :
    stored tasks id r = true ↔ tasks.lookup id = some (.settled r) := by
  unfold stored
  cases tasks.lookup id with
  | none => constructor <;> intro h <;> cases h
  | some promise =>
    cases promise with
    | pending => constructor <;> intro h <;> cases h
    | settled outcome =>
      constructor
      · intro ok
        rw [of_decide_eq_true ok]
      · intro eq
        cases eq
        exact decide_eq_true rfl

def World.valid (s : World) : Prop :=
  s.tasks.unhandled = [] ∧ s.host.reports = [Async.undef] ∧
    stored s.tasks 0 (ready 0) = true ∧
    match s.phase with
    | .reported obs =>
      let last := obs.last
      0 < last.call.id ∧
      stored s.tasks last.call.id (reply last.call.id last.result) = true
    | _ => False

instance (s : World) : Decidable s.valid := by
  unfold World.valid
  cases s.phase <;> dsimp only <;> infer_instance

def Program.check (p : Program) (strict : Bool) : Bool :=
  (p.run strict 9).any (fun t => decide t.valid)

def Program.all (p : Program) : Bool := p.check false && p.check true

end JsProof.Test262.AsyncForYield
