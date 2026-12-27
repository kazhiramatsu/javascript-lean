import Test262AsyncFromSyncDelegate
import Test262Reaction

/-!
Native reaction jobs. The adapter determines a finite plan of
observations at submission because these closed iterators do not inspect
the client's mutable state. Events after a pause become visible only
when the corresponding job actually reaches the head of the host FIFO.
Calls that inspect the queue, modify methods or issue concurrent requests
are outside this fragment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncFromSync
def Payload.value : Payload → Async.Value
  | .undef => .scalar .undef
  | .num n => .scalar (.number (.ofNat n))
  | .text units => .scalar (.text units)
  | .saved => .object 0
  | .injected => .object 1
  | .fault .badResult => .object 2
  | .fault .missingThrow => .object 3
  | .fault .closeResult => .object 4
  | .testError => .testError 0

/-- Fresh object for each iterator result. Promise and object identities
    have disjoint tags. The five distinguished errors use reserved ids. -/
def Result.outcome (id : Nat) : Result → Async.Outcome
  | .item _ _ => .fulfilled (.object (id+5))
  | .reject e => .rejected e.value

def Wait.outcome (id : Nat) : Wait → Async.Outcome
  | .wrapper (.item v _) | .returnArgument v | .returnBody v => .fulfilled v.value
  | .wrapper (.reject e) => .rejected e.value
  | .adapter r => r.outcome id

inductive Message (α : Type) where
  | resume (id source : Nat) (w : Wait) (tail : Step)
  | client (src dst : Nat) (kind : α)
  deriving Repr

inductive Trace where
  | submit (id : Nat) (q : Request)
  | operation (event : Event)
  | settle (id : Nat) (r : Result)
  deriving Repr, DecidableEq

structure Machine (α β : Type) where
  extra : β
  tasks : Async.State (Message α) := {}
  phase : Phase := .suspendedStart
  active : Option Nat := none
  log : List Trace := []
  answers : List (Nat × Result) := []
  deriving Repr

abbrev Job (α : Type) := Async.Job (Message α)

variable {α β : Type}

def Machine.pop (s : Machine α β) : Machine α β :=
  {s with tasks := {s.tasks with queue := s.tasks.queue.tail}}

def Machine.settle (s : Machine α β) (id : Nat) (out : Async.Outcome) :
    Option (Machine α β) := do
  let tasks ← s.tasks.settle id out
  pure {s with tasks}

def Machine.link (s : Machine α β) (id : Nat) (k : α) : Option (Nat × Machine α β) := do
  let dst := s.tasks.fresh
  let tasks ← s.tasks.alloc.subscribe id (.client id dst k)
  pure (dst,{s with tasks})

/-- Each await or unwrap splits the synchronous prefix from its continuation.
    Other queued work keeps its place. A rejected source is handled in this
    turn, before a host unhandled-rejection checkpoint. -/
def Machine.suspend (s : Machine α β) (id : Nat) (wait : Wait) (tail : Step) :
    Option (Machine α β) := do
  let src := s.tasks.fresh
  let tasks ← s.tasks.alloc.settle src (wait.outcome src)
  let tasks ← tasks.subscribe src (.resume id src wait tail)
  pure {s with tasks}

def drive (id : Nat) (result : Result) (s : Machine α β) :
    List Event → Option (Machine α β)
  | [] => do
    let t ← s.settle id (result.outcome id)
    pure {t with
      active := none
      phase := result.phase
      log := s.log ++ [.settle id result]
      answers := s.answers ++ [(id,result)]}
  | evt :: events =>
    let t := {s with log := s.log ++ [.operation evt]}
    match evt with
    | .pause wait => t.suspend id wait ⟨events,result⟩
    | _ => drive id result t events

/-- No other request is in flight in the admitted clients. A second
    submission before settlement is outside this interface. -/
def Machine.submit (s : Machine α β) (q : Request) (step : Step) :
    Option (Nat × Machine α β) := do
  guard s.active.isNone
  let id := s.tasks.fresh
  let t := {s with active := some id, tasks := s.tasks.alloc, log := s.log ++ [.submit id q]}
  let u ← drive id step.result t step.events
  pure (id,u)

def Machine.request (s : Machine α β) (g : Generator) (q : Request) :=
  s.submit q (advance g s.phase q)

def Machine.resume (s : Machine α β) (id src : Nat) (w : Wait) (tail : Step)
    (out : Async.Outcome) : Option (Machine α β) := do
  guard (s.active = some id)
  guard (out = w.outcome src)
  drive id tail.result s tail.events

/-- Reading a result uses the original capability's recorded identity
    and the actual settlement delivered to this particular handler. -/
def Machine.answer (s : Machine α β) (id : Nat) (out : Async.Outcome) : Option Result := do
  let (_,r) ← s.answers.find? (fun entry => entry.1 == id)
  guard (out = r.outcome id)
  pure r

abbrev Client (α β : Type) :=
  Machine α β → Nat → Nat → α → Async.Outcome → Option (Machine α β)

def dispatch (client : Client α β) (s : Machine α β) : Job α → Option (Machine α β)
  | (.resume id src w tail,out) => s.resume id src w tail out
  | (.client src dst k,out) => client s src dst k out

def engine (client : Client α β) : Reactions.Engine (Machine α β) (Job α) :=
  ⟨fun s => s.tasks.queue,Machine.pop,dispatch client⟩

end JsProof.Test262.AsyncFromSync
