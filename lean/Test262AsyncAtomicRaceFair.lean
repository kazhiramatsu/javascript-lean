import Test262AsyncAtomicRaceParent

/-!
Safety allows any finite or infinite scheduler delays. After the cross-agent job has been enqueued, eventual service of the enabled job and its continuation is equivalent to reporting. Early notification schedules no job.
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

/-- A delay means the scheduler is doing unrelated work. In particular
there is no upper bound on the number of intervening steps. -/
structure Clock (agent : Nat) where
  phase : Nat → Phase
  start : phase 0 = .pendingJob
  next : ∀ n, phase (n+1) = phase n ∨ Tick agent (phase n) (phase (n+1))

def Serviced (c : Clock agent) : Prop :=
  ∀ n, c.phase n ≠ .reported → ∃ d, c.phase (n+d) ≠ c.phase n

def Completed (c : Clock agent) : Prop :=
  ∃ n, c.phase n = .reported

theorem monotone (c : Clock agent) (n d : Nat) :
    remaining (c.phase (n+d)) ≤ remaining (c.phase n) := by
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    rw [← Nat.add_assoc]
    cases c.next (n+d) with
    | inl same => rw [same]; exact ih
    | inr step =>
      have now := cost (Steps.next step .idle)
      exact Nat.le_trans (Nat.le.intro (by rw [Nat.add_comm]; exact now)) ih

theorem final (c : Clock agent) (done : c.phase n = .reported) (d : Nat) :
    c.phase (n+d) = .reported := by
  have bound := monotone c n d
  rw [done] at bound
  cases last : c.phase (n+d) <;> rw [last] at bound
  · cases bound
  · cases bound

theorem completion_iff (c : Clock agent) : Completed c ↔ Serviced c := by
  constructor
  · rintro ⟨t,done⟩ n ready
    exact ⟨t,fun same => ready (same.symm.trans (by rw [Nat.add_comm]; exact final c done n))⟩
  · intro fair
    obtain ⟨d,changed⟩ := fair 0 (by rw [c.start]; intro bad; cases bad)
    rw [c.start,Nat.zero_add] at changed
    cases atD : c.phase d with
    | pendingJob => exact False.elim (changed atD)
    | reported => exact ⟨d,atD⟩
    | awaiting =>
      obtain ⟨e,another⟩ := fair d (by rw [atD]; intro bad; cases bad)
      have bound := monotone c d e
      rw [atD] at bound another
      cases atE : c.phase (d+e) with
      | reported => exact ⟨_,atE⟩
      | awaiting => exact False.elim (another atE)
      | pendingJob =>
        rw [atE] at bound
        exact False.elim (Nat.not_succ_le_self 1 bound)

def stalled (agent : Nat) : Clock agent := ⟨fun _ => .pendingJob,rfl,fun _ => .inl rfl⟩

theorem needs_service (agent : Nat) : ¬ Completed (stalled agent) := by
  rintro ⟨_,bad⟩
  cases bad

def prompt (agent : Nat) : Clock agent where
  phase
    | 0 => .pendingJob
    | 1 => .awaiting
    | _+2 => .reported
  start := rfl
  next := by
    intro n
    cases n with
    | zero => exact .inr (.resolve (awakened_once agent).1)
    | succ n =>
      cases n with
      | zero => exact .inr (.resume resumed.1 resumed.2.2.2.1)
      | succ => exact .inl rfl

theorem possible (agent : Nat) : Serviced (prompt agent) :=
  (completion_iff _).mp ⟨2,rfl⟩

theorem single_report (c : Clock agent) (fair : Serviced c) :
    ∃ n, ∀ d, (c.phase (n+d)).messages = [notifiedText] ∧
      (c.phase (n+d)).state.queue = [] ∧ (c.phase (n+d)).state.unhandled = [] := by
  obtain ⟨n,done⟩ := (completion_iff c).mpr fair
  exact ⟨n,fun d => by rw [final c done d]; exact ⟨rfl,rfl,rfl⟩⟩

end JsProof.Test262.AsyncAtomicRace
