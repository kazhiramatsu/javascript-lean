import Test262AsyncAtomicNotifyObjects
import Test262AsyncAtomicFastDrain

/-!
Wait-list linearization and cross-agent resolution for ECMA-262 (2025) sections 25.4.3.12–13. The parent sends a host job to the owning agent. It cannot invoke a foreign capability.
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

abbrev WaitState := AtomicNotify.State

/-- The agent signifier gives an address in the cluster. Each capability
number is private to that agent. This worker uses 0 for its async callback
and 1 for its sole waitAsync call. -/
def pending (id : Nat) := sleeper id 1
def sent (id : Nat) := Effect.send id 1 notifiedText
def owner (parent : Nat) (ids : List Nat) := ∀ x ∈ ids, parent ≠ x

def enroll (key : Nat) (ids : List Nat) (s : WaitState S) : WaitState S :=
  match ids with
  | [] => s
  | _::_ => {s with waiting := fun k =>
      if k = key then s.waiting key ++ ids.map pending else s.waiting k}

theorem enrolled (key : Nat) (ids : List Nat) (s : WaitState S) :
    (enroll key ids s).waiting key = s.waiting key ++ ids.map pending ∧
    (∀ k, k ≠ key → (enroll key ids s).waiting k = s.waiting k) ∧
    (enroll key ids s).events = s.events ∧ (enroll key ids s).extra = s.extra := by
  cases ids with
  | nil => exact ⟨(List.append_nil _).symm,fun _ _ => rfl,rfl,rfl⟩
  | cons => exact ⟨ite_eq_left rfl,fun _ ne => ite_eq_right ne,rfl,rfl⟩

theorem individual (key id : Nat) (s : WaitState S) :
    enroll key [id] s = AsyncAtomicNotify.add id key 1 s := rfl

def notify (parent key : Nat) (c : AtomicNotify.Count)
    (early late : List Nat) (s : WaitState S) : Nat × WaitState S :=
  let (n,t) := AtomicNotify.notify parent key c (enroll key early s)
  (n,enroll key late t)

theorem mapped (workers : owner parent ids) :
    (ids.map pending).map (AtomicNotify.dispatch parent) = ids.map sent := by
  induction ids with
  | nil => rfl
  | cons id ids ih =>
    have ne := workers id (.head _)
    rw [List.map_cons,List.map_cons,List.map_cons,
      ih (fun i mem => workers i (.tail _ mem))]
    rw [pending,sleeper,AtomicNotify.dispatch,ite_eq_right ne]
    rfl

theorem enough (xs : List Waiter) (ok : c.used xs.length = xs.length) :
    AtomicNotify.select c xs = ⟨xs,[]⟩ :=
  AtomicNotify.select_iff.mpr ⟨List.append_nil _,ok.symm⟩

structure Cut (s t : WaitState S) (key : Nat) (early late : List Nat) (n : Nat) : Prop where
  count : n = early.length
  jobs : t.events = s.events ++ early.map sent
  waiting : t.waiting key = late.map pending
  frame : ∀ k, k ≠ key → t.waiting k = s.waiting k
  extra : t.extra = s.extra

/-- One notify linearization. The registration lists may have either
order. A later registration cannot recover a missed notification. -/
theorem at_cut (s : WaitState S) (free : s.waiting key = [])
    (workers : owner parent early) (late : List Nat)
    (all : c.used early.length = early.length) :
    let (n,t) := notify parent key c early late s
    Cut s t key early late n := by
  obtain ⟨waiting,left,events,extra⟩ := enrolled key early s
  rw [free,List.nil_append] at waiting
  obtain ⟨n,t,acted⟩ :=
    (show ∃ n t, AtomicNotify.notify parent key c (enroll key early s) = (n,t)
      from ⟨_,_,rfl⟩)
  obtain ⟨lateWait,right,log,payload⟩ := enrolled key late t
  dsimp only [notify]
  rw [acted]
  dsimp only
  rw [AtomicNotify.notify,waiting,enough _ (by rw [List.length_map]; exact all)] at acted
  cases acted
  refine ⟨by rw [List.length_map],?_,?_,?_,payload.trans extra⟩
  · rw [log]
    dsimp only
    rw [events,mapped workers]
  · rw [lateWait]
    dsimp only
    rw [ite_eq_left rfl,List.nil_append]
  · intro k ne
    exact (right k ne).trans ((ite_eq_right ne).trans (left k ne))

theorem Cut.all_iff {s t : WaitState S} (h : Cut s t key early late n) :
    n = (early ++ late).length ↔ late = [] := by
  rw [h.count,List.length_append]
  constructor
  · intro same
    have nil : late.length = 0 := Nat.add_left_cancel
      (show early.length + late.length = early.length + 0 from same.symm)
    exact List.length_eq_zero_iff.mp nil
  · rintro rfl
    rfl

theorem member {ids : List Nat} {id : Nat} (f : Nat → α) (rest : List α) (mem : id ∈ ids) :
    f id ∈ rest ++ ids.map f := by
  have inMap : f id ∈ ids.map f := by
    induction mem with
    | head => exact .head _
    | tail _ _ ih => exact .tail _ ih
  induction rest with
  | nil => exact inMap
  | cons _ _ ih => exact .tail _ ih

theorem Cut.every {s t : WaitState S} (h : Cut s t key early late n) :
    ∀ id ∈ early, sent id ∈ t.events := by
  intro id mem
  rw [h.jobs]
  exact member sent _ mem

theorem Cut.pending {s t : WaitState S} (h : Cut s t key early late n) :
    ∀ id ∈ late, pending id ∈ t.waiting key := by
  intro id mem
  rw [h.waiting]
  exact member AsyncAtomicRace.pending [] mem

theorem Cut.stable {s t : WaitState S} (h : Cut s t key early [] n)
    (parent : Nat) (c : AtomicNotify.Count) :
    let (count,u) := AtomicNotify.notify parent key c t
    count = 0 ∧ u.extra = t.extra ∧ u.events = t.events ∧ ∀ k, u.waiting k = t.waiting k :=
  AtomicNotify.vacant parent key c t h.waiting

end JsProof.Test262.AsyncAtomicRace
