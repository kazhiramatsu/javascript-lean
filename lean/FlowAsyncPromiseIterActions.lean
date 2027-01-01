import FlowAsyncPromiseIterStart

/-! Reactions keep the synchronous event log fixed. The item callback
    checks its position, resolves the aggregate when required, and only
    then retires its own dependent capability. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncPromiseIterComposition
open Values
open AsyncPromiseIter (Subject Event File Failure Attempt Work Ledger Batch Phase)
open Flow (Runs)

open AsyncPromiseIter (arrayResult undef)
variable {m : System} {s t : World} {c : Code Unit} {out : Option Batch}

def Action (m : System) (code : Code Unit) (s : World) (out : Option Batch) :=
  ∀ {t}, Runs m code s () t ↔ ∃ b, out = some b ∧ t = ⟨s.effects,b⟩

def guardStep {A : Type} (b : Bool) (next : Code A) : Code A :=
  if b then next else .blocked "invalid promise transition"

theorem guard_iff {A : Type} {v : A} {b : Bool} {next : Code A} :
    Runs m (guardStep b next) s v t ↔ b = true ∧ Runs m next s v t := by
  cases b with
  | false =>
    constructor
    · intro bad; cases bad
    · rintro ⟨bad,_⟩; cases bad
  | true => exact ⟨fun ok => ⟨rfl,ok⟩,And.right⟩

theorem Action.blocked {why : String} : Action m (.blocked why) s none := by
  intro t
  constructor
  · intro bad; cases bad
  · rintro ⟨_,bad,_⟩; cases bad

theorem Action.guard (cond : Bool) (ok : Action m c s out) :
    Action m (guardStep cond c) s (do guard cond; out) := by
  cases cond
  · exact blocked
  · exact ok

theorem Action.read {k : World → Code Unit} (h : Action m (k s) s out) :
    Action m (.read k) s out := fun {_} => Runs.read_iff.trans h

theorem Action.stop (b : Batch) :
    Action m (.write ⟨s.effects,b⟩ (.done ())) s (some b) := by
  intro t
  rw [Runs.write_iff,Runs.done_iff]
  constructor
  · rintro ⟨_,rfl⟩; exact ⟨_,rfl,rfl⟩
  · rintro ⟨_,ok,rfl⟩; cases ok; exact ⟨rfl,rfl⟩

theorem Action.record (op : Ledger → Option Ledger) {f : Ledger → Option Batch}
    (ok : ∀ p, Action m c (s.store p) (f p)) :
    Action m (record op c) s (op s.ledger >>= f) := by
  intro t
  rw [AsyncPromiseIterComposition.record,Runs.read_iff,demand_iff]
  constructor
  · rintro ⟨p,run,more⟩
    rw [run]
    exact (ok p).mp (Runs.write_iff.mp more)
  · cases got : op s.ledger with
    | none => rintro ⟨_,bad,_⟩; cases bad
    | some p => exact fun h => ⟨_,rfl,.write ((ok p).mpr h)⟩

def resolve (op : AsyncPromiseIter.Op) (i n : Nat) (x : Text) (k : Code Unit) : Code Unit :=
  match op with
  | .race | .any => record (fun p => p.settle 0 (.fulfilled (.scalar (.text x)))) k
  | .all | .allSettled =>
    if i+1 == n then record (fun p => p.settle 0 arrayResult) k else k

theorem Action.resolve (op : AsyncPromiseIter.Op) (i n : Nat) (x : Text) {f : Ledger → Option Batch}
    (ok : ∀ p, Action m c (s.store p) (f p)) :
    Action m (resolve op i n x c) s (AsyncPromiseIter.element op s.ledger i n x >>= f) := by
  cases op with
  | race | any =>
    rw [AsyncPromiseIterComposition.resolve,AsyncPromiseIter.element]
    apply Action.record
    exact ok
  | all | allSettled =>
    rw [AsyncPromiseIterComposition.resolve,AsyncPromiseIter.element]
    split
    · apply Action.record; exact ok
    · exact ok _

def put (op : AsyncPromiseIter.Op) (i n sink : Nat) (x : Text) : Code Unit :=
  .read fun w =>
    guardStep (w.batch.received.length == i && i < n) <|
      resolve op i n x <| record (fun p => p.settle sink undef) <|
        .read fun sent =>
          .write {sent with batch := {sent.batch with received := sent.batch.received ++ [x]}}
            (.done ())

theorem put_exact (op : AsyncPromiseIter.Op) (i n sink : Nat) (x : Text) :
    Action m (put op i n sink x) s (s.batch.put op i n sink x) := by
  rw [Batch.put]
  apply Action.read
  apply Action.guard
  apply Action.resolve
  intro p
  apply Action.record
  exact fun _ => Action.read (Action.stop _)

end JsProof.Test262.AsyncPromiseIterComposition
