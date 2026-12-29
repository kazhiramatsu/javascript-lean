import Test262AsyncAtomicImmediate
import Test262AtomicNotify

/-!
ECMA-262 (2025) §§25.4.3.14, 27.2.4.1. Reserve identities while exposing the input promises, then subscribe in array iteration order. No reaction is queued during registration.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncAtomicNotify
open Objects.DataViews (Format Span Bytes zeros residue)
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open AtomicWaitGate (Layout)
open AtomicCell (Scalar Record Serial)
open AtomicImmediate (Query Response Probe Environment Responds respond respond_iff admitted
  gate area fmt inspected Good good_iff)

open AtomicNotify (Effect Waiter)
open AsyncAtomicImmediate (Work Ledger Job reserved arrayResult unitResult failedResult entry
  sequence Pending listen Ready During Collected collect shift Assertion Verified asserted
  asserted_iff ResultLog signal Delivered)

def notifiedText := ascii "ok"
def notifiedValue := Datum.text notifiedText
def fulfilled := Async.Outcome.fulfilled (.scalar notifiedValue)

def answers : Nat → List Datum
  | 0 => []
  | n+1 => notifiedValue :: answers n

theorem length_answers (n : Nat) : (answers n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih

/-- Consecutive capability pairs. The first is exposed as the wait
promise. The second is a fresh identity reserved for the ignored result
of the later Promise.all element subscription. -/
inductive Phase where
  | created | registered | resolved

def promise (j i : Nat) : Phase → Async.Promise Work
  | .created => .pending []
  | .registered => .pending [.slot i (j+1)]
  | .resolved => .settled fulfilled

def Slice (p : Phase) (s : Ledger) (j i : Nat) : Nat → Prop
  | 0 => True
  | n+1 => s.lookup j = some (promise j i p) ∧
      s.lookup (j+1) = some (.pending []) ∧ Slice p s (j+2) (i+1) n

theorem Slice.frame (ok : Slice p s j i n)
    (kept : ∀ id, j ≤ id → Async.State.lookup t id = s.lookup id) : Slice p t j i n := by
  induction n generalizing j i with
  | zero => exact True.intro
  | succ n ih =>
    obtain ⟨input,ignored,tail⟩ := ok
    exact ⟨(kept _ (Nat.le_refl _)).trans input,(kept _ (Nat.le_succ _)).trans ignored,
      ih tail (fun id large => kept id (Nat.le_trans (Nat.le_add_right _ 2) large))⟩

theorem Slice.ignored (ok : Slice p s j i n) : Pending s j (answers n) := by
  induction n generalizing j i with
  | zero => exact True.intro
  | succ n ih => exact ⟨ok.2.1,ih ok.2.2⟩

def create (s : Ledger) : Nat → Ledger
  | 0 => s
  | n+1 => create s.alloc.alloc n

theorem create_fresh (s : Ledger) (n : Nat) :
    (create s n).fresh = s.fresh + 2*n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [create,ih,Nat.mul_succ,← Nat.add_assoc,Nat.add_right_comm]
    rfl

theorem create_keeps (s : Ledger) (n : Nat) :
    (create s n).queue = s.queue ∧ (create s n).unhandled = s.unhandled ∧
    ∀ id, id < s.fresh → (create s n).lookup id = s.lookup id := by
  induction n generalizing s with
  | zero => exact ⟨rfl,rfl,fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨jobs,clean,saved⟩ := ih s.alloc.alloc
    refine ⟨jobs,clean,?_⟩
    intro id old
    exact (saved _ (Nat.lt_succ_of_lt (Nat.lt_succ_of_lt old))).trans
      ((s.alloc.alloc_preserves _ (Nat.lt_succ_of_lt old)).trans (s.alloc_preserves _ old))

theorem create_slice (s : Ledger) (n i : Nat) : Slice .created (create s n) s.fresh i n := by
  induction n generalizing s i with
  | zero => exact True.intro
  | succ n ih =>
    have preserved := (create_keeps s.alloc.alloc n).2.2
    exact ⟨(preserved _ (Nat.lt_succ_of_lt (Nat.lt_succ_self _))).trans
      ((s.alloc.alloc_preserves _ (Nat.lt_succ_self _)).trans s.allocated),
      (preserved _ (Nat.lt_succ_self _)).trans s.alloc.allocated,ih s.alloc.alloc (i+1)⟩

def subscribe (s : Ledger) (j i : Nat) : Nat → Option Ledger
  | 0 => some s
  | n+1 => do
    let t ← s.subscribe j (.slot i (j+1))
    subscribe t (j+2) (i+1) n

structure Frame (s t : Ledger) (j : Nat) : Prop where
  saved : ∀ k, k < j → t.lookup k = s.lookup k
  unhandled : t.unhandled = s.unhandled
  next : t.fresh = s.fresh

theorem subscribed (ok : Slice .created s j i n) :
    ∃ t, subscribe s j i n = some t ∧ Frame s t j ∧ t.queue = s.queue ∧
      Slice .registered t j i n := by
  induction n generalizing s j i with
  | zero => exact ⟨s,rfl,⟨fun _ _ => rfl,rfl,rfl⟩,rfl,True.intro⟩
  | succ n ih =>
    let u := s.put j (promise j i .registered)
    have rest : Slice .created u (j+2) (i+1) n :=
      ok.2.2.frame fun k high => s.put_other _ _ _ (Nat.ne_of_lt
        (Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt (Nat.lt_succ_self _)) high))
    obtain ⟨t,ran,kept,jobs,more⟩ := ih rest
    refine ⟨t,repack (Async.State.subscribe_pending ok.1 _) ran,⟨?_,kept.unhandled,kept.next⟩,
      jobs,?_,?_,more⟩
    · intro k low
      exact (kept.saved _ (Nat.lt_succ_of_lt (Nat.lt_succ_of_lt low))).trans
        (s.put_other _ _ _ (Nat.ne_of_gt low))
    · exact (kept.saved _ (Nat.lt_succ_of_lt (Nat.lt_succ_self _))).trans (s.put_here _ _)
    · exact (kept.saved _ (Nat.lt_succ_self _)).trans
        ((s.put_other _ _ _ (Nat.ne_of_lt (Nat.lt_succ_self _))).trans ok.2.1)

end JsProof.Test262.AsyncAtomicNotify
