import Test262PromiseDictionaryNativeHistory

/-!
The source supplies native promises, primitive resolver arguments, or an already installed delayed rejection. Element reactions run native resolving functions synchronously. The resulting fulfillment handlers' own derived promises are distinct. A fresh null-prototype result cannot be assimilated when it lacks an own then.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.PromiseDictionaryNative
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open PromiseDictionary (Variant)
open PromiseDictionaryLedger (Signal Event)

inductive Task where
  | element (index unused : Nat)
  | delayedReject (target : Nat) (value : Async.Value) (unused : Nat)
  | inspect (derived : Nat)
  | report (ignored : Nat)
  deriving Repr

abbrev Queue := Async.State Task

structure Machine where
  result : Nat
  jobs : Queue
  log : History
  checks : List Async.Outcome := []
  reports : List Async.Outcome := []

abbrev Observer := Store → Async.Outcome → Bool

def success := Async.Outcome.fulfilled (.scalar .undef)

def projected : Async.Value → Option V
  | .scalar d => some (.primitive d)
  | .object id | .testError id => some (.object id)
  | .promise _ => none

def wrapped : V → Option Async.Value
  | .primitive d => some (.scalar d)
  | .object id => some (.object id)
  | .symbol _ => none

def respond (s : Machine) : Signal → Option Queue
  | .silent => some s.jobs
  | .reject reason => do s.jobs.settle s.result (.rejected (← wrapped reason))
  | .resolve id => do
    let o ← s.log.active.heap.node id
    guard (o.prototype.isNone && (o.own (key "then")).isNone)
    s.jobs.settle s.result (.fulfilled (.object id))

def applyEvent (op : Variant) (s : Machine) (e : Event) : Option Machine := do
  let (pulse,log) ← advance op s.log e
  let t := {s with log}
  return {t with jobs:=← respond t pulse}

def element (op : Variant) (s : Machine) (i : Nat) (r : Async.Outcome) : Option Machine := do
  let value := match r with
    | .fulfilled x | .rejected x => x
  applyEvent op s (.call i r.isRejection (← projected value))

def after (s : Machine) (id : Nat) : Option Machine := do
  return {s with jobs:=← s.jobs.settle id success}

def dispatch (op : Variant) (observe : Observer) (s : Machine) (r : Async.Outcome) :
    Task → Option Machine
  | .element i ignored => do
    guard s.checks.isEmpty
    after (← element op s i r) ignored
  | .delayedReject target x ignored => do
    guard (r = success)
    after {s with jobs:=← s.jobs.settle target (.rejected x)} ignored
  | .inspect derived => do
    -- The observer is last in the accepted chains. In particular no
    -- further callback may use a property-helper-modified dictionary.
    guard (s.checks.isEmpty && s.jobs.queue.isEmpty && observe s.log.active.heap r)
    after {s with checks:=s.checks ++ [r]} derived
  | .report ignored => after {s with reports:=s.reports ++ [r]} ignored

def pop (s : Machine) := {s with jobs:={s.jobs with queue:=s.jobs.queue.tail}}

def engine (op : Variant) (watch : Observer) : Reactions.Engine Machine (Async.Job Task) :=
  ⟨fun s => s.jobs.queue,pop,fun s job => dispatch op watch s job.2 job.1⟩

def attach (q : Queue) (source : Nat) (task : Nat → Task) : Option Queue :=
  q.alloc.subscribe source (task q.fresh)

def listener (s : Machine) : Option Machine := do
  let q ← attach s.jobs s.result .inspect
  let q ← attach q s.jobs.fresh .report
  return {s with jobs:=q}

theorem reject_preserves {s : Machine} {reason : V} {x : Async.Value} {r : Async.Outcome}
    (cast : wrapped reason = some x) (done : s.jobs.lookup s.result = some (.settled r)) :
    respond s (.reject reason) = some s.jobs := by
  rw [respond,cast]
  exact Async.State.settle_ignored done _

theorem delayed_only {s : Machine} {source : Nat} {task : Nat → Task}
    {r : Async.Outcome} (slot : s.jobs.lookup source = some (.settled r))
    (old : source < s.jobs.fresh) :
    ∃ q, attach s.jobs source task = some q ∧
      q.queue = s.jobs.queue ++ [(task s.jobs.fresh,r)] := by
  have past := (s.jobs.alloc_preserves source old).trans slot
  exact ⟨_,Async.State.subscribe_settled past _,rfl⟩
end JsProof.Test262.PromiseDictionaryNative
