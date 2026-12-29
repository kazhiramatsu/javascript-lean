import Test262AsyncAtomicRaceWorker

/-!
Both threads perform exactly one action between their own synchronization points. After any number of unsuccessful counter polls, the worker announces and both successful loads precede notify. The DoWait registration occupies one of four possible positions relative to those caller operations.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncAtomicRace
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open Objects.DataViews (Format Span Bytes zeros residue)
open AtomicCell (Scalar Step Reply Record Serial Transfer)
open AtomicAgent (View)
open AtomicImmediate (area fmt inspected)
open AtomicNotify (Effect Waiter)
open AsyncAtomicNotify (sleeper notifiedText)
open AsyncAtomicAgent (Ledger message unit Reading Started)
open Async (Outcome)

inductive Place where
  | beforeFirst
  | beforeSecond
  | beforeNotify
  | missed
  deriving DecidableEq, Repr, Lean.ToExpr

inductive Event where
  | load (expected : Bool)
  | announce
  | register
  | notify
  deriving DecidableEq, Repr

def spins : Nat → List Event
  | 0 => []
  | n+1 => .load false :: spins n

def afterAdd : Place → List Event
  | .beforeFirst => [.register,.load true,.load true,.notify]
  | .beforeSecond => [.load true,.register,.load true,.notify]
  | .beforeNotify => [.load true,.load true,.register,.notify]
  | .missed => [.load true,.load true,.notify,.register]

def schedule (polls : Nat) (place : Place) :=
  spins polls ++ (.announce :: afterAdd place)

/-- The projection records the successful worker increment and all
counter loads. Registration includes the DoWait data load. Notification
operates on the wait list, without a read of the data cell. -/
def project (v : View) : List Event → List (Sum Record Record)
  | [] => []
  | .load flag :: tail =>
    .inr (inspected v.layout (AtomicAgent.bit flag)) :: project v tail
  | .announce :: tail => .inr (AtomicAgent.mark v) :: project v tail
  | .register :: tail => .inl (inspected v.layout 0) :: project v tail
  | .notify :: tail => project v tail

def applySchedule : List Event → WaitState S → Option Nat → Option Nat × WaitState S
  | [],s,k => (k,s)
  | .notify::rest,s,_ =>
    let (n,t) := AtomicNotify.notify 0 0 .unlimited s
    applySchedule rest t (some n)
  | .register::rest,s,k => applySchedule rest (enroll 0 [1] s) k
  | _::rest,s,k => applySchedule rest s k

def earlier (place : Place) := if place = .missed then [] else [1]
def later (place : Place) := if place = .missed then [1] else []

theorem replayed (s : WaitState S) (polls : Nat) (place : Place) :
    applySchedule (schedule polls place) s none =
      let (n,t) := notify 0 0 .unlimited (earlier place) (later place) s
      (some n,t) := by
  induction polls with
  | succ _ ih => exact ih
  | zero => cases place <;> rfl

def clear : WaitState Unit := ⟨(),fun _ => [],[]⟩

def accepted (place : Place) := place ≠ .missed

theorem earlier_owner (place : Place) : owner 0 (earlier place) := by
  intro id mem
  unfold earlier at mem
  split at mem
  · cases mem
  · cases mem with
    | head => decide
    | tail _ more => cases more

theorem race (s : WaitState S) (empty : s.waiting 0 = []) (polls : Nat) (place : Place) :
    ∃ count t, applySchedule (schedule polls place) s none = (some count,t) ∧
      Cut s t 0 (earlier place) (later place) count ∧
      (count = 1 ↔ accepted place) := by
  have proof := at_cut (key := 0) (c := .unlimited) s empty (earlier_owner place) (later place) rfl
  refine ⟨_,_,replayed s polls place,proof,?_⟩
  rw [proof.count]
  cases place <;> unfold accepted <;> decide

theorem notified (polls : Nat) (place : Place) (timely : accepted place) :
    ∃ t, applySchedule (schedule polls place) clear none = (some 1,t) ∧
      t.waiting 0 = [] ∧ t.events = [sent 1] := by
  obtain ⟨count,t,run,proof,ok⟩ := race clear rfl polls place
  rw [ok.mpr timely] at run
  exact ⟨t,run,by rw [proof.waiting,later,ite_eq_right timely]; rfl,
    by rw [proof.jobs,earlier,ite_eq_right timely]; rfl⟩

theorem lost (polls : Nat) :
    ∃ t, applySchedule (schedule polls .missed) clear none = (some 0,t) ∧
      t.waiting 0 = [pending 1] ∧ t.events = [] := by
  obtain ⟨count,t,run,proof,_⟩ := race clear rfl polls .missed
  rw [proof.count] at run
  exact ⟨t,run,proof.waiting,proof.jobs⟩

end JsProof.Test262.AsyncAtomicRace
