import Test262AsyncForYieldData
import Test262PromiseFrame

/-!
Every capability is allocated through Async.State. The wrapper promise
and the async-from-sync adapter have separate reactions. A bare yield
also awaits undefined before publishing its iterator result. The optional
catch after the outer .then still subscribes and runs on fulfillment.

Object 0 is reserved for the sole transported payload. Each promise giving
an iterator result (or rejecting with a fresh error) owns the opaque handle
id+1. Only the matching continuation may project its result or error.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncForYield
open Async (Outcome unitResult)
open AsyncForWrite (Input Exit)

inductive Tag where
  | unwrap (adapter : Nat) (item : Bool)
  | resume (adapter : Nat) (item : Bool)
  | publish
  | first (child : Nat)
  | returning
  | closed (wrapper : Nat)
  | second (child : Nat)
  | done (child : Nat)
  | caught (child : Nat)
  deriving Repr, DecidableEq

abbrev Job := Async.Job Tag
abbrev Tasks := Async.State Tag

inductive Op where
  | alloc
  | settle (id : Nat) (r : Outcome)
  | on (id : Nat) (tag : Tag)
  deriving Repr

def Op.apply (s : Tasks) : Op → Option Tasks
  | .alloc => some s.alloc
  | .settle id r => s.settle id r
  | .on id tag => s.subscribe id tag

def issue (s : Tasks) : List Op → Option Tasks
  | [] => some s
  | a :: rest => do issue (← a.apply s) rest

theorem applied {s t : Tasks} {op : Op} (h : op.apply s = some t) : Async.Local s t := by
  cases op with
  | alloc => cases h; exact Async.Local.alloc _
  | settle => exact Async.Local.settle h
  | on => exact Async.Local.subscribe h

theorem issued {s t : Tasks} {ops} (h : issue s ops = some t) : Async.Local s t := by
  induction ops generalizing s with
  | nil => cases h; exact Async.Local.refl _
  | cons a rest ih =>
    rw [issue] at h
    obtain ⟨_,first,later⟩ := Async.bind_some h
    exact (applied first).trans (ih later)

def ready (id : Nat) : Outcome := .fulfilled (.object (id+1))

def reply (id : Nat) : Exit → Outcome
  | .ok () => ready id
  | .error _ => .rejected (.object (id+1))

def wrapped (v : Destructuring.Value) (item : Bool) : Outcome :=
  if item then .fulfilled (AsyncForWrite.wire v) else unitResult

def adapter (id : Nat) (item : Bool) (v : Destructuring.Value) : List Op :=
  [.alloc,.alloc,.settle (id+1) (wrapped v item),.on (id+1) (.unwrap id item),
    .on id (.resume id item)]

def awaitValue (id : Nat) (r : Outcome) (tag : Tag) : List Op :=
  [.alloc,.settle id r,.on id tag]

def start (p : Program) (x : Input) : List Op :=
  [.alloc] ++ adapter 1 true x.value ++ [.alloc,.on 0 (.first 3)] ++
    if p.catches then [.alloc,.on 3 (.caught 4)] else []

def awaitClose (id : Nat) : List Op := awaitValue id (ready id) (.closed id)

-- Inside the first callback, the nested request begins synchronously.
-- Register both nested reactions before returning from that callback.
def nested (id child dest : Nat) (beginWork : List Op) : List Op :=
  [.alloc] ++ beginWork ++ [.alloc,.on id (.second child),.alloc,.on child (.done (child+1)),
    .settle dest unitResult]

def secondReply (last : Last) : List Op :=
  [.settle last.call.id (reply last.call.id last.result)]

theorem launched {p : Program} {x : Input} {t : Tasks} (h : issue {} (start p x) = some t) :
    0 < t.fresh ∧ t.lookup 0 = some (.pending [.first 3]) ∧
    t.queue = [(.unwrap 1 true,wrapped x.value true)] := by
  unfold start adapter wrapped AsyncForWrite.wire at h
  unfold wrapped AsyncForWrite.wire
  cases catches : p.catches <;> rw [catches] at h <;>
    cases v : AsyncForWrite.transport x.value <;> rw [v] at h <;>
    cases h <;> exact ⟨Nat.zero_lt_succ _,rfl,rfl⟩

end JsProof.Test262.AsyncForYield
