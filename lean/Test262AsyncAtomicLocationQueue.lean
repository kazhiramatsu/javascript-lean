import Test262AsyncAtomicLocationIndex

/-!
Critical sections act on the validated byte offset. An enrollment on one location cannot affect a notification on another. The two gap notifications are inert for every possible schedule, even with registrations between them.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncAtomicLocation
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
open AsyncAtomicRace (Clock Serviced Polling Repeated First clear pending sent failed Caught)
open AsyncAtomicPair (Agent expected second counters)
open AtomicWaitGate (Layout)

abbrev Queue := AtomicNotify.State Unit

def enroll (v : View) (x : Agent) (s : Queue) :=
  AsyncAtomicNotify.add x.id (point v x) 1 s

def ring (v : View) (i : Nat) (s : Queue) :=
  AtomicNotify.notify 0 (offset v i) .unlimited s

def flag (b : Bool) : Nat := if b then 1 else 0
def slot (x : Agent) (b : Bool) := if b then [pending x.id] else []
def signal (x : Agent) (b : Bool) := if b then [sent x.id] else []

structure Frame (v : View) (s : Queue) (left right : Bool) (events : List Effect) : Prop where
  first : s.waiting (point v .a) = slot .a left
  second : s.waiting (point v .b) = slot .b right
  other : ∀ k, k ≠ point v .a → k ≠ point v .b → s.waiting k = []
  emitted : s.events = events

theorem start (v : View) : Frame v clear false false [] := ⟨rfl,rfl,fun _ _ _ => rfl,rfl⟩

theorem Frame.enterA (h : Frame v s false right es) :
    Frame v (enroll v .a s) true right es := by
  have added := AsyncAtomicRace.enrolled (point v .a) [1] s
  refine ⟨added.1.trans ?_,(added.2.1 _ (Ne.symm (separate v).1)).trans h.second,
    fun k ka kb => (added.2.1 k ka).trans (h.other k ka kb),h.emitted⟩
  rw [h.first]; rfl

theorem Frame.enterB (h : Frame v s left false es) :
    Frame v (enroll v .b s) left true es := by
  have added := AsyncAtomicRace.enrolled (point v .b) [2] s
  refine ⟨(added.2.1 _ (separate v).1).trans h.first,added.1.trans ?_,
    fun k ka kb => (added.2.1 k kb).trans (h.other k ka kb),h.emitted⟩
  rw [h.second]; rfl

theorem Frame.vacant (h : Frame v s left right es) (i : Nat)
    (ka : offset v i ≠ point v .a) (kb : offset v i ≠ point v .b) :
    (ring v i s).1 = 0 ∧ Frame v (ring v i s).2 left right es := by
  obtain ⟨zero,_,same,rest⟩ := AtomicNotify.vacant 0 (offset v i) .unlimited s (h.other _ ka kb)
  exact ⟨zero,(rest _).trans h.first,(rest _).trans h.second,
    fun k a b => (rest _).trans (h.other k a b),same.trans h.emitted⟩

theorem Frame.gap1 (h : Frame v s left right es) :
    (ring v 1 s).1 = 0 ∧ Frame v (ring v 1 s).2 left right es :=
  h.vacant 1 (separate v).2.1 (separate v).2.2.1

theorem Frame.gap3 (h : Frame v s left right es) :
    (ring v 3 s).1 = 0 ∧ Frame v (ring v 3 s).2 left right es :=
  h.vacant 3 (separate v).2.2.2.1 (separate v).2.2.2.2

theorem fire (v : View) (x : Agent) (s : Queue)
    (h : s.waiting (point v x) = slot x ready) :
    let nt := ring v (position x) s
    nt.1 = flag ready ∧ nt.2.waiting (point v x) = [] ∧
      (∀ k, k ≠ point v x → nt.2.waiting k = s.waiting k) ∧
      nt.2.events = s.events ++ signal x ready := by
  dsimp only [ring]
  change (AtomicNotify.notify 0 (point v x) .unlimited s).1 = _ ∧
    (AtomicNotify.notify 0 (point v x) .unlimited s).2.waiting _ = _ ∧
    (∀ k, _ → (AtomicNotify.notify 0 (point v x) .unlimited s).2.waiting k = _) ∧
    (AtomicNotify.notify 0 (point v x) .unlimited s).2.events = _
  rw [AtomicNotify.notify,h,AtomicNotify.unlimited]
  refine ⟨by cases ready <;> rfl,ite_eq_left rfl,fun k ne => ite_eq_right ne,?_⟩
  cases x <;> cases ready <;> rfl

theorem Frame.noticeB (h : Frame v s left right es) :
    (ring v 2 s).1 = flag right ∧
    Frame v (ring v 2 s).2 left false (es ++ signal .b right) := by
  obtain ⟨n,free,rest,events⟩ := fire v .b s h.second
  rw [h.emitted] at events
  exact ⟨n,(rest _ (separate v).1).trans h.first,free,
    fun k a b => (rest k b).trans (h.other k a b),events⟩

theorem Frame.noticeA (h : Frame v s left right es) :
    (ring v 0 s).1 = flag left ∧
    Frame v (ring v 0 s).2 false right (es ++ signal .a left) := by
  obtain ⟨n,free,rest,events⟩ := fire v .a s h.first
  rw [h.emitted] at events
  exact ⟨n,free,(rest _ (Ne.symm (separate v).1)).trans h.second,
    fun k a b => (rest k a).trans (h.other k a b),events⟩

end JsProof.Test262.AsyncAtomicLocation
