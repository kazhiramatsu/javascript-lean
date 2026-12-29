import Test262AtomicRetryExecution

/-!
All complete retry schedules have the same externally checked values. Partial schedules admit extensions. Safety holds even for arbitrarily long periods of starvation and does not imply unconditional termination.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicRetry
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open Objects.DataViews (Format Span Bytes zeros residue)
open AtomicCell (Scalar Record Serial)
open AtomicAgent (View)
open AtomicImmediate (inspected)
open AtomicNotify (Effect Waiter Count)
open AsyncAtomicPair (Agent)
open AtomicWaitGate (Layout)

open AtomicNotify (State notify)

def Client.view : Client → View
  | .idle => .short
  | .pair m => m.view

def Client.width : Client → Nat
  | .idle => 2
  | .pair m => m.layout.count

def Client.running : Client → Nat
  | .idle => 0
  | .pair m => m.running

def Client.agents : Client → Nat
  | .idle => 1
  | .pair _ => 2

def Capability (big : Bool) : Prop :=
  let l : Layout := ⟨big,true,1⟩
  AtomicAccess.access .wait l.target AtomicCell.firstIndex () = (.ok ⟨l.fixed.record,0,0⟩,()) ∧
  AtomicImmediate.choose (AtomicImmediate.compared l 1) (inspected l 0).reply.result .infinity =
    some .mismatch

def Pair (m : Mode) (checks : List Claim) :=
  (∀ cs first, Steps m .empty cs (.done first) → Drained m cs first checks) ∧
  (∀ cs p, Steps m .empty cs p → ∃ tail first, Steps m p tail (.done first)) ∧
  (∀ i, (m.args i).check m.layout = some (m.call i)) ∧
  delay m.delay = some .infinity ∧
  AtomicImmediate.choose (AtomicImmediate.compared m.layout 0)
    (inspected m.layout 0).reply.result .infinity = none

def Behavior (p : Program) : Prop :=
  match p.client with
  | .idle => Idle p.checks
  | .pair m => Pair m p.checks

structure Runs (_strict : Bool) (p : Program) (n : Nat) : Prop where
  complete : p.checks = prescribed p.client
  capable : Capability p.client.view.layout.big
  safe : Behavior p
  checked : n = totalChecks p.client

theorem run_iff : run strict p = some n ↔ Runs strict p n := by
  constructor
  · intro ok
    rw [run] at ok
    obtain ⟨_,syn,more⟩ := unpack ok
    have right := of_decide_eq_true (GeneratorMeta.guarded syn)
    obtain ⟨_,_,done⟩ := unpack more
    cases done
    refine ⟨right,AtomicAgent.capability _,?_,rfl⟩
    unfold Behavior
    rw [right]
    cases p.client with
    | idle => exact idle
    | pair m => exact ⟨fun _ _ => drained,fun _ _ h => extend (h.valid trivial),
        requested_byte m,(unbounded m).1,(unbounded m).2.2.1⟩
  · intro ok
    rw [ok.checked,run,ok.complete]
    cases p.client with
    | idle => rfl
    | pair m =>
      cases m with
      | shared => rfl
      | split v => cases v <;> rfl

/-- Both preliminary probes are inert even when arrival intervenes.
Their order in the source is enforced by prescribed and the parser. -/
theorem gaps {s : SourceState} (h : Frame fresh (.split v) p s) :
    let left := notify 0 (AsyncAtomicLocation.offset v 1) .unlimited s
    let right := notify 0 (AsyncAtomicLocation.offset v 3) .unlimited s
    (left.1 = 0 ∧ Frame fresh (.split v) p left.2) ∧
    (right.1 = 0 ∧ Frame fresh (.split v) p right.2) :=
  ⟨h.gap (probes v).2.2.1 rfl _,h.gap (probes v).2.2.2 rfl _⟩

theorem starved (m : Mode) (n : Nat) :
    Steps m .empty (List.replicate n .miss) .empty ∧
    progress (List.replicate n .miss) = 0 := by
  induction n with
  | zero => exact ⟨.nil,rfl⟩
  | succ n ih =>
    rw [List.replicate_succ]
    exact ⟨.cons (.miss rfl rfl) ih.1,(Nat.zero_add _).trans ih.2⟩

theorem can_stall (m : Mode) : ¬ Fair m (fun _ => .empty) := by
  intro fair
  obtain ⟨_,_,_,closed⟩ := fair.finishes 0
  cases closed

end JsProof.Test262.AtomicRetry
