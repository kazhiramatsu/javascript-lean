import Test262AsyncAtomicPollTimer

/-!
A single Promise.then or a three-slot Promise.all with the same final assignment handler. Expiry and reaction jobs are distinct. The array is published only by the last handler.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncAtomicPoll
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open Objects.DataViews (Bytes zeros)
open AtomicCell (Scalar Record Serial)
open AtomicImmediate (area fmt inspected)
open AtomicNotify (Effect Waiter)
open AsyncAtomicNotify (sleeper requests addAll)
open AsyncAtomicExpiry (expired)
open AtomicWaitGate (Layout)
open AsyncAtomicImmediate (Work Ledger Job unitResult arrayResult)
open Async (Outcome)

open AsyncAtomicNotify (WaitState create subscribe)
open AsyncAtomicImmediate (shift)

def value (x : Text) : Outcome := .fulfilled (.scalar (.text x))

structure State where
  archive : WaitState Unit
  tasks : Ledger
  remaining : Nat
  cells : List (Option Text)
  order : List Nat := []
  reply : Option (List Text) := none

/-- For one promise, 0 is the exposed capability. For Promise.all, 0
is the aggregate and each input owns the next even-numbered capability.
The immediate successor of each is its reaction's result promise. -/
def prepare (k : Kind) : Option State := do
  let reserved : Ledger := ({} : Ledger).alloc.alloc
  let pending ← match k with
    | .single => some reserved
    | .group _ => subscribe (create reserved 3) 2 0 3
  let tasks ← pending.subscribe 0 .examine
  let count := match k with
    | .single => 0
    | .group _ => 3
  pure { archive := enrolled k, tasks, remaining := count, cells := List.replicate count none }

structure Starts (k : Kind) (s : State) : Prop where
  run : prepare k = some s
  waiters : s.archive = enrolled k
  vacant : s.tasks.queue = []
  unanswered : s.reply = none
  handler : s.tasks.lookup 0 = some (.pending [.examine])
  result : s.tasks.lookup 1 = some (.pending [])
  listens : ∀ b, k = .group b →
    AsyncAtomicNotify.Slice .registered s.tasks 2 0 3

theorem starts (k : Kind) : ∃ s, Starts k s := by
  cases k with
  | single =>
    let s : State := ⟨enrolled .single,
      ({} : Ledger).alloc.alloc.put 0 (.pending [.examine]),0,[],[],none⟩
    exact ⟨s,rfl,rfl,rfl,rfl,rfl,rfl,fun _ eq => by cases eq⟩
  | group big =>
    let waiting : Ledger := create ({} : Ledger).alloc.alloc 3
    let bound := ((waiting.put 2 (.pending [.slot 0 3])).put 4
      (.pending [.slot 1 5])).put 6 (.pending [.slot 2 7])
    let s : State := ⟨enrolled (.group big),bound.put 0 (.pending [.examine]),
      3,[none,none,none],[],none⟩
    exact ⟨s,rfl,rfl,rfl,rfl,rfl,rfl,fun _ _ =>
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩⟩

def State.due (s : State) (i : Nat) : Option State := do
  let (live,t) := timeout 0 0 i s.archive
  if !live then pure s
  else do
    let tasks ← s.tasks.settle i (value expired)
    pure {s with archive := t, tasks}

def cell : List α → Nat → Option α
  | [], _ => none
  | x::_,0 => some x
  | _::xs,i+1 => cell xs i

theorem cell_set {xs : List α} (free : cell xs i = some old) (x : α) :
    cell (xs.set i x) i = some x := by
  induction xs generalizing i with
  | nil => cases free
  | cons y ys ih =>
    cases i with
    | zero => rfl
    | succ j => exact ih free

def State.store (s : State) (i : Nat) (x : Text) : Option State := do
  let slot ← cell s.cells i
  if slot.isSome then pure s
  else do
    let n+1 := s.remaining | none
    let cells := s.cells.set i (some x)
    let jobs ← if n = 0 then s.tasks.settle 0 arrayResult else some s.tasks
    pure {s with cells,remaining := n,tasks := jobs,order := s.order ++ [i]}

def State.release (s : State) (i : Nat) (r : Outcome) : Option State := do
  let jobs ← s.tasks.settle i r
  pure {s with tasks := jobs}

/-- Assign the value and resolve the otherwise ignored result of then
with the assignment's value. The data array has one own entry per slot. -/
def State.assign (s : State) (k : Kind) (v : Async.Value) : Option State := do
  guard s.reply.isNone
  let xs ← match k,v with
    | .single,.scalar (.text x) => some [x]
    | .group _,.object 0 => s.cells.mapM (fun x => x)
    | _,_ => none
  let next ← s.release 1 (.fulfilled v)
  pure {next with reply := some xs}

/-- Each step consumes just the head job. Array writes follow the
captured index, independently of the resolution order. -/
def State.react (s : State) (k : Kind) : Option State := do
  let (handler,.fulfilled v)::tail := s.tasks.queue | none
  let t := {s with tasks := shift s.tasks tail}
  match handler with
  | .examine => t.assign k v
  | .slot i ignored =>
    let .scalar (.text x) := v | none
    let u ← t.store i x
    u.release ignored unitResult
  | .signal => none

inductive Task where
  | expiry (i : Nat)
  | job
  deriving Repr, Lean.ToExpr, DecidableEq

def step (k : Kind) (s : State) : Task → Option State
  | .expiry i => s.due i
  | .job => s.react k

def drive (k : Kind) : State → List Task → Option State
  | s,[] => some s
  | s,a::xs => do drive k (← step k s a) xs

end JsProof.Test262.AsyncAtomicPoll
