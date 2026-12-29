import Test262AsyncAtomicDeadlineMemory

/-!
Waiter lists are indexed by block and byte offset. An expired deadline can only remove a record still present. Admission to the original job rules out such preemption.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncAtomicDeadline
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

open AsyncAtomicNotify (WaitState Woken sleeper add signals notifiedText notifiedValue
  fulfilled deliver direct Single Prototypes Exposed Present allocate)

open AtomicNotify (select notify normalize)
open AsyncAtomicNotify (arrived)

def notified (caller key count : Nat) (s : WaitState S) :=
  notify caller key (normalize (.ofNat count)) (add caller key 0 s)

/-- One registered waiter is removed for every exact positive count. -/
theorem selected (positive : 0 < n) (small : n ≤ 2^53) (w : Waiter) :
    select (normalize (.ofNat n)) [w] = ⟨[w],[]⟩ := by
  rw [AtomicNotify.positive small]
  apply AtomicNotify.select_iff.mpr
  refine ⟨rfl,?_⟩
  exact (Nat.min_eq_right positive).symm

theorem completed {s : WaitState S} (positive : 0 < n) (small : n ≤ 2^53)
    (clear : s.waiting key = []) (caller : Nat) :
    let (count,t) := notified caller key n s
    count = 1 ∧ Woken s t key 0 1 := by
  obtain ⟨queued,other,events,state⟩ := arrived caller key 0 1 s
  change (add caller key 0 s).waiting key = _ at queued
  rw [clear,List.nil_append] at queued
  change (add caller key 0 s).waiting key = [sleeper caller 0] at queued
  dsimp only [notified,notify]
  rw [queued,selected positive small]
  refine ⟨rfl,ite_eq_left rfl,?_,state,?_⟩
  · dsimp only
    change s.events ++ [AtomicNotify.dispatch caller (sleeper caller 0)] = _
    rw [sleeper,AtomicNotify.dispatch,ite_eq_left rfl]
    rfl
  · exact fun k ne => (ite_eq_right ne).trans (other _ ne)

/-- ES2025 §25.4.3.15 in the isolated fresh-cell projection. A job that
finds a different waiter configuration is outside this projection. -/
def expire (caller key : Nat) (s : WaitState S) : Option (WaitState S) :=
  match s.waiting key with
  | [] => some s
  | [w] =>
    if w = sleeper caller 0 then
      let timed := Waiter.pending caller 0 (ascii "timed-out")
      some {s with
        waiting := fun i => if i = key then [] else s.waiting i
        events := s.events ++ [AtomicNotify.dispatch caller timed]}
    else none
  | _ => none

theorem cancelled {s : WaitState S} (clear : s.waiting key = []) (caller : Nat) :
    expire caller key s = some s := by rw [expire,clear]

/-- A genuine timeout *would* produce a different event before notification.
This branch is unreachable while the original Job runs on this agent. -/
theorem live {s : WaitState S} (clear : s.waiting key = []) (caller : Nat) :
    ∃ t, expire caller key (add caller key 0 s) = some t ∧
      t.events = s.events ++ [.resolve 0 (ascii "timed-out")] ∧
      t.waiting key = [] ∧ (notify caller key (.finite 1) t).1 = 0 := by
  have queued : (add caller key 0 s).waiting key = [sleeper caller 0] := by
    dsimp only [add]
    rw [ite_eq_left rfl,clear]
    rfl
  rw [expire,queued]
  dsimp only
  rw [ite_eq_left rfl]
  refine ⟨_,rfl,?_,ite_eq_left rfl,?_⟩
  · rw [AtomicNotify.dispatch,ite_eq_left rfl]
    rfl
  · dsimp only [notify]
    rw [ite_eq_left rfl,AtomicNotify.empty]
    rfl

end JsProof.Test262.AsyncAtomicDeadline
