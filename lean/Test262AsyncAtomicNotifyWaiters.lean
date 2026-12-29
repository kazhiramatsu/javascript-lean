import Test262AsyncAtomicNotifyEnroll

/-!
Waiters are appended at the selected block and byte index. Removing the full prefix sends same-agent capability resolutions in FIFO order and keeps all other locations and old events.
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

abbrev WaitState := AtomicNotify.State

def sleeper (caller id : Nat) : Waiter := .pending caller id notifiedText

def requests (caller j : Nat) : Nat → List Waiter
  | 0 => []
  | n+1 => sleeper caller j :: requests caller (j+2) n

def signals (j : Nat) : Nat → List Effect
  | 0 => []
  | n+1 => .resolve j notifiedText :: signals (j+2) n

def add (caller key id : Nat) (s : WaitState S) : WaitState S :=
  {s with waiting := fun i =>
    if i = key then s.waiting key ++ [sleeper caller id] else s.waiting i}

def addAll (caller key j : Nat) (s : WaitState S) : Nat → WaitState S
  | 0 => s
  | n+1 => addAll caller key (j+2) (add caller key j s) n

theorem arrived (caller key j n : Nat) (s : WaitState S) :
    let t := addAll caller key j s n
    t.waiting key = s.waiting key ++ requests caller j n ∧
    (∀ k, k ≠ key → t.waiting k = s.waiting k) ∧ t.events = s.events ∧ t.extra = s.extra := by
  induction n generalizing j s with
  | zero => exact ⟨(List.append_nil _).symm,fun _ _ => rfl,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨waiting,other,events,state⟩ := ih (j+2) (add caller key j s)
    refine ⟨?_,?_,events,state⟩
    · dsimp only [addAll]
      rw [waiting]
      dsimp only [add]
      rw [ite_eq_left rfl,List.append_assoc]
      rfl
    · exact fun k ne => (other _ ne).trans (ite_eq_right ne)

theorem request_count (caller j n : Nat) : (requests caller j n).length = n := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ (ih _)

theorem dispatch (caller j n : Nat) :
    (requests caller j n).map (AtomicNotify.dispatch caller) = signals j n := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    rw [requests,List.map_cons,ih,signals]
    rw [sleeper,AtomicNotify.dispatch,ite_eq_left rfl]

def wake (caller key j n : Nat) (s : WaitState S) :=
  AtomicNotify.notify caller key .unlimited (addAll caller key j s n)

structure Woken (s t : WaitState S) (key j n : Nat) : Prop where
  cleared : t.waiting key = []
  delivered : t.events = s.events ++ signals j n
  retained : t.extra = s.extra
  other : ∀ k, k ≠ key → t.waiting k = s.waiting k

theorem notify_all (caller key j n : Nat) (s : WaitState S) (clear : s.waiting key = []) :
    (wake caller key j n s).1 = n ∧ Woken s (wake caller key j n s).2 key j n := by
  obtain ⟨waiting,other,events,state⟩ := arrived caller key j n s
  rw [clear,List.nil_append] at waiting
  dsimp only [wake,AtomicNotify.notify]
  rw [waiting,AtomicNotify.unlimited]
  refine ⟨request_count _ _ _,ite_eq_left rfl,?_,state,?_⟩
  · dsimp only
    rw [events,dispatch]
  · exact fun k ne => (ite_eq_right ne).trans (other _ ne)

theorem Woken.repeated {s t : WaitState S} (ok : Woken s t key j n) (caller : Nat) (c : AtomicNotify.Count) :
    let (count,u) := AtomicNotify.notify caller key c t
    count = 0 ∧ u.extra = t.extra ∧ u.events = t.events ∧ ∀ k, u.waiting k = t.waiting k :=
  AtomicNotify.vacant caller key c t ok.cleared

end JsProof.Test262.AsyncAtomicNotify
