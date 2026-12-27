import Test262AsyncPromiseIterLedger

/-!
Only one reaction can run at a time. When an ordinary string iterator
produces several already-fulfilled values, the first settling reaction
queues the observer behind all other pending element reactions. The two
$DONE notifications of a mistaken complaint are both visible.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseIter
open Values

def element (op : Op) (s : Ledger) (index total : Nat) (x : Text) : Option Ledger :=
  match op with
  | .race | .any => s.settle 0 (.fulfilled (.scalar (.text x)))
  | .all | .allSettled => if index+1 == total then s.settle 0 arrayResult else some s

theorem later_ignored {s : Ledger} {r : Async.Outcome}
    (first : s.lookup 0 = some (.settled r)) (op : Op) (index total : Nat) (x : Text) :
    element op s index total x = some s := by
  cases op <;> simp only [element,Async.State.settle_ignored first,ite_self]

def Batch.put (b : Batch) (op : Op) (index total discarded : Nat) (x : Text) : Option Batch := do
  guard (b.received.length == index && index < total)
  let s ← element op b.ledger index total x
  let s ← s.settle discarded undef
  return {b with ledger := s,received := b.received ++ [x]}

def Verdict.result : Verdict → Async.Outcome
  | .verified | .complaint => undef
  | .assertion => assertionFailure

def Verdict.signals : Verdict → List Bool
  | .verified | .assertion => []
  | .complaint => [false]

def Batch.check (b : Batch) (f : File) (log : Trace) (r : Async.Outcome) : Option Batch := do
  guard (b.inspected.isNone && b.verdict.isNone)
  let result ← (f.callback r).evaluate log b.received r
  let s ← b.ledger.settle 1 result.result
  return {b with
    ledger := s, inspected := some r, verdict := some result
    notices := b.notices ++ result.signals}

def Batch.finish (b : Batch) (r : Async.Outcome) : Option Batch := do
  guard (r == undef || r == assertionFailure)
  let s ← b.ledger.settle 2 undef
  return {b with ledger := s,notices := b.notices ++ [r == undef]}

def perform (f : File) (log : Trace) (b : Batch) : Work → Async.Outcome → Option Batch
  | .element i n discard,.fulfilled (.scalar (.text x)) => b.put f.op i n discard x
  | .inspect,r => b.check f log r
  | .report,r => b.finish r
  | _,_ => none

inductive Phase where
  | item (index : Nat)
  | inspect
  | report
  deriving Repr, DecidableEq

def Work.phase : Work → Phase
  | .element i _ _ => .item i
  | .inspect => .inspect
  | .report => .report

def Batch.shift (b : Batch) (tail : List (Async.Job Work)) : Batch :=
  {b with ledger := {b.ledger with queue := tail}}

def advance (f : File) (log : Trace) (b : Batch) (phase : Phase) : Option Batch := do
  let (task,payload) :: tail := b.ledger.queue | none
  guard (task.phase == phase)
  perform f log (b.shift tail) task payload

theorem advance_fifo {f log b phase next} (ran : advance f log b phase = some next) :
    ∃ task payload tail, b.ledger.queue = (task,payload)::tail ∧ task.phase = phase ∧
      perform f log (b.shift tail) task payload = some next := by
  unfold advance at ran
  split at ran
  · rename_i task payload tail queue
    obtain ⟨same,performed⟩ := guardSome ran
    exact ⟨task,payload,tail,queue,beq_iff_eq.mp same,performed⟩
  · cases ran

def drain (f : File) (log : Trace) (b : Batch) : List Phase → Option Batch
  | [] => some b
  | p::ps => advance f log b p >>= fun next => drain f log next ps

inductive Runs (f : File) (log : Trace) : Batch → List Phase → Batch → Prop
  | done {b} : Runs f log b [] b
  | next {b p next ps last} : advance f log b p = some next →
      Runs f log next ps last → Runs f log b (p::ps) last

theorem drain_iff (f : File) (log : Trace) (b : Batch) (ps : List Phase) (last : Batch) :
    drain f log b ps = some last ↔ Runs f log b ps last := by
  induction ps generalizing b with
  | nil =>
    constructor
    · intro done; cases Option.some.inj done; exact .done
    · intro ran; cases ran; rfl
  | cons p ps ih =>
    rw [drain]
    constructor
    · intro ok
      obtain ⟨next,performed,done⟩ := bindSome ok
      exact .next performed ((ih _).mp done)
    · intro ran
      cases ran with
      | next step tail =>
        rw [step]
        exact (ih _).mpr tail

def plan (op : Op) : Except Failure (List Text) → List Phase
  | .error _ => [.inspect,.report]
  | .ok [] => if op == .race then [] else [.inspect,.report]
  | .ok xs => (List.range xs.length).map Phase.item ++ [.inspect,.report]

def Batch.quiet (b : Batch) : Bool :=
  b.ledger.queue.isEmpty && b.ledger.unhandled.isEmpty &&
    (List.range b.ledger.fresh).all (fun i =>
      match b.ledger.lookup i with
      | some (.settled _) => true
      | _ => false)

def Batch.complete (b : Batch) : Bool :=
  b.quiet && b.inspected.isSome && b.verdict == some .verified && b.notices == [true]

def File.run (f : File) : Option Batch := do
  let a ← prepare f.input
  let first ← f.start a
  drain f a.effects first (plan f.op a.result)

def File.check (f : File) : Bool := f.run.any Batch.complete

def File.Execution (f : File) (last : Batch) : Prop :=
  ∃ a first, prepare f.input = some a ∧ f.start a = some first ∧
    Runs f a.effects first (plan f.op a.result) last

def File.Success (f : File) (last : Batch) : Prop := f.Execution last ∧ last.complete = true

theorem File.run_iff (f : File) (last : Batch) : f.run = some last ↔ f.Execution last := by
  unfold run Execution
  constructor
  · intro ok
    obtain ⟨a,issued,ok⟩ := bindSome ok
    obtain ⟨first,queued,ran⟩ := bindSome ok
    exact ⟨a,first,issued,queued,(drain_iff _ _ _ _ _).mp ran⟩
  · rintro ⟨a,first,issued,queued,ran⟩
    simp only [issued,Option.bind_eq_bind,Option.bind_some,queued]
    exact (drain_iff _ _ _ _ _).mpr ran

theorem File.Execution.unique {f : File} {last other}
    (a : f.Execution last) (b : f.Execution other) : last = other :=
  Option.some.inj (((f.run_iff _).mpr a).symm.trans ((f.run_iff _).mpr b))

theorem File.check_iff (f : File) : f.check = true ↔ ∃ last, f.Success last := by
  unfold check
  constructor
  · intro ok
    cases ran : f.run with
    | none => rw [ran] at ok; cases ok
    | some last =>
      rw [ran] at ok
      exact ⟨last,(f.run_iff _).mp ran,ok⟩
  · rintro ⟨last,run,done⟩
    rw [(f.run_iff _).mpr run]
    exact done

end JsProof.Test262.AsyncPromiseIter
