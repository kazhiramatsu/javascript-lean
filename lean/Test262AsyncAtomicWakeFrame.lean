import Test262AsyncAtomicWakeMemory

/-!
Lift an arbitrary serial list of atomic memory operations into the state used by notifications. Actions.iff keeps the checked transfers, byte reads, writes and the absence of any waiter or delivery change in the same theorem.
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

open AtomicNotify (State)
open AtomicAgent (Ordered)

/-- The extra state tracks the actual shared bytes. Neither the
waiter lists nor the externally visible delivery log are reset. -/
abbrev Store := AtomicNotify.State Bytes

def write (a : Span) (s : Store) (r : Record) : Store :=
  {s with extra := r.commit a s.extra}

inductive Actions (f : Format) (a : Span) : Store → List Record → Store → Prop where
  | nil : Actions f a s [] s
  | step : a.read s.extra = r.prior → r.Checked f → r.call.step.atomic = true →
      Actions f a (write a s r) xs t → Actions f a s (r::xs) t

theorem Actions.frame (ok : Actions f a s rs t) :
    Serial f a rs s.extra t.extra ∧ Ordered rs ∧
      t.waiting = s.waiting ∧ t.events = s.events := by
  induction ok with
  | nil => exact ⟨.nil,(fun _ h => by cases h),rfl,rfl⟩
  | step prior check sc _ ih =>
    refine ⟨.cons prior check ih.1,?_,ih.2.2⟩
    intro x mem
    cases mem with
    | head => exact sc
    | tail _ rest => exact ih.2.1 _ rest

theorem applySerial {s : Store} (ok : Serial f a rs s.extra h)
    (sc : Ordered rs) : Actions f a s rs {s with extra := h} := by
  generalize same : s.extra = bytes at ok
  induction ok generalizing s with
  | nil => rw [← same]; exact .nil
  | cons prior check _ ih =>
    refine .step ((congrArg a.read same).trans prior) check (sc _ (.head _)) ?_
    apply ih sc.tail
    rw [write,same]

theorem Actions.iff (f : Format) (a : Span) (s t : Store) (rs : List Record) :
    Actions f a s rs t ↔ Serial f a rs s.extra t.extra ∧ Ordered rs ∧
      t.waiting = s.waiting ∧ t.events = s.events := by
  constructor
  · exact Actions.frame
  · rintro ⟨serial,sc,same,events⟩
    have done := applySerial (s := s) serial sc
    cases s
    cases t
    dsimp only at same events done
    cases same; cases events
    exact done

theorem Actions.pending (ok : Actions f a s rs t)
    (waiting : s.waiting key = [sleeper worker promise]) :
    t.waiting key = [sleeper worker promise] ∧ t.events = s.events :=
  ⟨by rw [ok.frame.2.2.1,waiting],ok.frame.2.2.2⟩

theorem changed (v : View) (little : Bool) (op : Action) (s : Store)
    (empty : (v.data little).read s.extra = 0) :
    ∃ t, Actions v.format (v.data little) s (writes v op) t ∧
      (v.data little).read t.extra = bytesAfter v op := by
  obtain ⟨bytes,serial,done⟩ := written v little op empty
  exact ⟨_,applySerial (s := s) serial (writes_sc v op),done⟩

def fresh (h : Bytes) : Store := ⟨h,fun _ => [],[]⟩

theorem populated (v : View) (little : Bool) (op : Action) (s : Store) (key : Nat)
    (free : s.waiting key = []) (empty : (v.data little).read s.extra = 0) :
    ∃ t, Actions v.format (v.data little) (AsyncAtomicNotify.add 1 key 1 s) (writes v op) t ∧
      t.waiting key = [sleeper 1 1] ∧ t.events = s.events ∧
      (v.data little).read t.extra = bytesAfter v op := by
  obtain ⟨t,act,done⟩ := changed v little op (AsyncAtomicNotify.add 1 key 1 s) empty
  obtain ⟨same,events⟩ := act.pending (AsyncAtomicExpiry.registers free 1 1)
  exact ⟨t,act,same,events,done⟩

end JsProof.Test262.AsyncAtomicWake
