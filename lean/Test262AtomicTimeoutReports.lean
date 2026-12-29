import Test262AtomicTimeoutClient

/-!
Each agent posts exactly one result. Publication order is unconstrained. The sorted branches use the real dense push and default UTF-16 array sort, while the unsorted branches receive identical messages.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicTimeout
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open Objects.DataViews (Bytes zeros)
open AtomicAgent (View)
open AtomicNotify (Effect Waiter Count State)
open AtomicSuspend (admit resume2023 syncTail2025 notified timed)
open AtomicBatch (held called)

open Objects
open AsyncAtomicPair (textual boxed)
variable {k : Kind}

abbrev Emission := Nat × Text

def emitted (k : Kind) (m : Schedule) : List Emission :=
  (winners k.count m.active).map (fun i => (i,notified)) ++
    (m.expired ++ m.timedLater).map (fun i => (i,timed))

def pattern (k : Kind) (count : Nat) :=
  List.replicate count notified ++ List.replicate (k.ids.length-count) timed

def expected (k : Kind) := pattern k k.amount

theorem map_id (ids : List Nat) (v : Text) :
    (ids.map (fun i => (i,v))).map Prod.fst = ids := by
  induction ids with
  | nil => rfl
  | cons i ids ih => exact congrArg (List.cons i) ih

theorem map_value (ids : List Nat) (v : Text) :
    (ids.map (fun i => (i,v))).map Prod.snd = List.replicate ids.length v := by
  induction ids with
  | nil => rfl
  | cons i ids ih => exact congrArg (List.cons v) ih

theorem accounted {inbox : List Emission} (ok : Admitted k.ids k.count m)
    (delivery : inbox.Perm (emitted k m)) :
    (inbox.map Prod.fst).Perm k.ids ∧ Unique (inbox.map Prod.fst) ∧
    (inbox.map Prod.snd).Perm (pattern k (hits k.count m.active)) := by
  have agents := AtomicBatch.mapped Prod.fst delivery
  have values := AtomicBatch.mapped Prod.snd delivery
  rw [emitted,List.map_append,map_id,map_id] at agents
  rw [emitted,List.map_append,map_value,map_value,(partition _ _).2,ok.timeouts] at values
  have all := agents.trans ok.outcomes
  exact ⟨all,ok.once.reorder all.symm,values⟩

theorem size (k : Kind) : (expected k).length = k.ids.length := by
  cases k <;> kernel_rfl

theorem default_sort (k : Kind) :
    ArraySort.Ordered textual ((expected k).map boxed) ((expected k).map boxed) := by
  apply ArraySort.sorted_iff.mp
  cases k <;> kernel_rfl

theorem only (member : v ∈ List.replicate n t) : v = (t : Text) := by
  induction n with
  | zero => cases member
  | succ n ih =>
    cases member with
    | head => rfl
    | tail _ h => exact ih h

theorem uniform (xs : List Text) (ok : ∀ x, x ∈ xs → x = t) :
    xs = List.replicate xs.length t := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have eq := ok x (.head _)
    cases eq
    exact congrArg (List.cons t) (ih (fun y mem => ok y (.tail _ mem)))

theorem unsorted (h : k.sorted = false) {xs : List Text} (order : xs.Perm (expected k)) :
    xs = expected k := by
  have un : expected k = List.replicate k.ids.length timed := by
    cases k <;> first | rfl | cases h
  have n := order.length_eq.trans (size k)
  rw [un] at order
  have eq := uniform xs (fun x member => only (transfer_mem order member))
  rw [n] at eq
  exact eq.trans un.symm

def Seen (k : Kind) (inbox reports : List Text) :=
  if k.sorted then
    (∀ i, AtomicBatch.Pushed i 0 inbox (AtomicBatch.writes i 0 inbox)) ∧
      ArraySort.Ordered textual (inbox.map boxed) (reports.map boxed)
  else inbox = reports

theorem seen_iff (order : xs.Perm (expected k)) :
    Seen k xs reports ↔ reports = expected k := by
  unfold Seen
  cases h : k.sorted with
  | false => rw [unsorted h order]; exact eq_comm
  | true =>
    have sorted := AtomicBatch.reordered (default_sort _) order
    constructor
    · intro ok
      exact AtomicBatch.boxed_injective (ok.2.unique sorted)
    · rintro rfl
      refine ⟨fun i => AtomicBatch.pushes i ?_,sorted⟩
      rw [Nat.zero_add,order.length_eq,size]
      exact Nat.le_trans k.bounds.2 (by decide)

end JsProof.Test262.AtomicTimeout
