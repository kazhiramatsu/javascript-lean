import Test262AsyncAtomicWakeFrame

/-!
Distinguish a nonmatching first read, a matching first read, a mutation during the pending wait and a mutation after expiry. Shared byte access changes neither the queue nor the timeout capability. The final probe has no waiter.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncAtomicWake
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
open AsyncAtomicAgent (Ledger message unit)
open Async (Outcome)
open AtomicWaitGate (Layout)
open AsyncAtomicExpiry (expired)

open AsyncAtomicExpiry (Expired expires signal)
open AsyncAtomicNotify (add)
open AtomicImmediate (Answer)

instance (op : Action) (place : Place) : Decidable (mismatch op place) :=
  inferInstanceAs (Decidable (observed op place ≠ 0))

def status (op : Action) (place : Place) : Answer :=
  if mismatch op place then .mismatch else .timed

theorem timeout_iff (op : Action) (place : Place) :
    status op place = .timed ↔ ¬ (place = .beforeWait ∧ op ≠ none ∧ op ≠ some .band) := by
  rw [← mismatch_iff,status]
  split
  next ne => exact ⟨(fun bad => by cases bad),fun bad => False.elim (bad ne)⟩
  next eq => exact ⟨fun _ => eq,fun _ => rfl⟩

def published : Answer → List Effect
  | .timed => [signal 1]
  | .mismatch => []

def submit (s : Store) : Store := add 1 0 1 s
def issue (v : View) (little : Bool) (op : Action) (s t : Store) :=
  Actions v.format (v.data little) s (writes v op) t

/-- In the first branch there is no timer and no wait capability. For
the other branches, expiration is an explicit host job. No deadline
is deduced from the shared memory values. -/
inductive Wait (v : View) (little : Bool) (op : Action) (s : Store) :
    Place → Answer → Store → Prop where
  | changed : issue v little op s t →
      AtomicImmediate.choose 0 (v.format.interpret ((v.data little).read t.extra))
        (AtomicImmediate.clamp limit) = some .mismatch →
      Wait v little op s .beforeWait .mismatch t
  | prior : issue v little op s u →
      v.format.interpret ((v.data little).read u.extra) = 0 →
      Expired u t 1 0 1 → Wait v little op s .beforeWait .timed t
  | held : (v.data little).read s.extra = 0 →
      issue v little op (submit s) (submit u) →
      (submit u).waiting 0 = [sleeper 1 1] →
      (submit u).events = s.events →
      Expired u t 1 0 1 → Wait v little op s .asleep .timed t
  | later : (v.data little).read s.extra = 0 →
      Expired s u 1 0 1 → issue v little op u t → Wait v little op s .afterTimeout .timed t

structure Follows (v : View) (little : Bool) (op : Action) (place : Place)
    (s t : Store) : Prop where
  trace : Wait v little op s place (status op place) t
  data : (v.data little).read t.extra = bytesAfter v op
  vacant : t.waiting 0 = []
  others : ∀ k, k ≠ 0 → t.waiting k = s.waiting k
  log : t.events = s.events ++ published (status op place)

theorem issue.submit {s t : Store} (a : issue v little op s t) :
    issue v little op (AsyncAtomicWake.submit s) (AsyncAtomicWake.submit t) := by
  obtain ⟨trace,sc,queue,events⟩ := a.frame
  refine (Actions.iff ..).mpr ⟨trace,sc,?_,events⟩
  rw [AsyncAtomicWake.submit,AsyncAtomicWake.submit,add,add]
  dsimp only
  rw [queue]

theorem follow (v : View) (little : Bool) (op : Action) (place : Place) (s : Store)
    (free : s.waiting 0 = []) (zero : (v.data little).read s.extra = 0) :
    ∃ t, Follows v little op place s t := by
  cases place with
  | beforeWait =>
    obtain ⟨u,act,word⟩ := changed v little op s zero
    have vacant := act.frame.2.2.1
    have log := act.frame.2.2.2
    by_cases ne : mismatch op .beforeWait
    · have ans : status op .beforeWait = .mismatch := ite_eq_left ne
      refine ⟨u,?_,word,by rw [vacant,free],fun k _ => by rw [vacant],?_⟩
      · rw [ans]
        exact .changed act (by rw [word,decoded]; exact early op _ ne)
      · rw [ans,log,published,List.append_nil]
    · have ans : status op .beforeWait = .timed := ite_eq_right ne
      obtain ⟨t,timer⟩ := expires (s := u) (key := 0) (by rw [vacant,free]) 1 1
      refine ⟨t,?_,by rw [timer.state,word],timer.empty,?_,?_⟩
      · rw [ans]
        exact .prior act (by rw [word,decoded]; exact (enrols op _ ne).1) timer
      · intro k ne
        rw [timer.others k ne,vacant]
      · rw [ans,timer.output,log]; rfl
  | asleep =>
    obtain ⟨u,act,word⟩ := changed v little op s zero
    have vacant := act.frame.2.2.1
    have free' : u.waiting 0 = [] := by rw [vacant,free]
    obtain ⟨t,timer⟩ := expires free' 1 1
    refine ⟨t,.held zero (issue.submit act) (AsyncAtomicExpiry.registers free' 1 1)
       act.frame.2.2.2 timer,by rw [timer.state,word],timer.empty,?_,?_⟩
    · intro k ne
      rw [timer.others k ne,vacant]
    · rw [timer.output,act.frame.2.2.2]; rfl
  | afterTimeout =>
    obtain ⟨u,timer⟩ := expires free 1 1
    obtain ⟨t,act,word⟩ := changed v little op u (by rw [timer.state,zero])
    refine ⟨t,.later zero timer act,word,?_,?_,?_⟩
    · rw [act.frame.2.2.1,timer.empty]
    · intro k ne
      rw [act.frame.2.2.1,timer.others k ne]
    · rw [act.frame.2.2.2,timer.output]; rfl

theorem Follows.notify (w : Follows v little op place s t) :
    (AtomicNotify.notify 0 0 .unlimited t).1 = 0 ∧
    (AtomicNotify.notify 0 0 .unlimited t).2.events = t.events ∧
    (AtomicNotify.notify 0 0 .unlimited t).2.extra = t.extra :=
  let absent := AtomicNotify.vacant 0 0 .unlimited t w.vacant
  ⟨absent.1,absent.2.2.1,absent.2.1⟩

end JsProof.Test262.AsyncAtomicWake
