import Test262AtomicBatchMemory
import ObjectArrayEnds

/-!
Dense report arrays append in publication order. Stable sort uses the real default UTF-16 comparator. The output is unique for every permutation, including clients without sort that only inspect identical strings.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicBatch
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open Objects.DataViews (Format Span Bytes zeros residue)
open AtomicCell (Scalar Record Serial)
open AtomicAgent (View)
open AtomicImmediate (inspected)
open AtomicNotify (Effect Waiter Count)
open AtomicWaitGate (Layout)

open AtomicRetry (Notice Arg)

open Objects
open AsyncAtomicPair (textual boxed)
variable {k : Kind}

def writes (i : Nat) : Nat → List Text → List ArrayEdit.Action
  | _,[] => []
  | n,s::ss => .put i n (boxed s) :: .resize i (n+1) :: writes i (n+1) ss

inductive Pushed (i : Nat) : Nat → List Text → List ArrayEdit.Action → Prop where
  | nil : Pushed i n [] []
  | more : n+1 ≤ Objects.ArraySearch.limit →
      (ArrayEnds.insert i n n [boxed s]).script = before →
      Pushed i (n+1) ss after → Pushed i n (s::ss) (before ++ after)

theorem pushes {ss : List Text} (i : Nat) (short : n + ss.length ≤ 4) : Pushed i n ss (writes i n ss) := by
  induction ss generalizing n with
  | nil => exact .nil
  | cons s ss ih =>
    have size : n+1+ss.length ≤ 4 := by
      rw [List.length_cons,Nat.add_comm ss.length,← Nat.add_assoc] at short
      exact short
    have bound := Nat.le_trans (Nat.le_add_right (n+1) ss.length) size
    exact .more (Nat.le_trans bound (by decide)) (ArrayEnds.push i n [boxed s]) (ih size)

theorem default_sort (k : Kind) :
    ArraySort.Ordered textual ((expected k).map boxed) ((expected k).map boxed) := by
  apply ArraySort.sorted_iff.mp
  cases k with
  | labels b | nan b => cases b <;> kernel_rfl
  | common | mixed => kernel_rfl

theorem sameText (straight : k.sorts = false) (i j : Nat) :
    message k i = message k j := by
  cases k with
  | labels | mixed => cases straight
  | common | nan => rfl

theorem constant {ids other : List Nat} (straight : k.sorts = false) (same : ids.Perm other) :
    ids.map (message k) = other.map (message k) := by
  induction same with
  | nil => rfl
  | cons _ _ ih => exact congrArg (List.cons _) ih
  | swap x y rest =>
    rw [List.map_cons,List.map_cons,List.map_cons,List.map_cons,sameText straight x y]
  | trans _ _ first second => exact first.trans second

def Seen (k : Kind) (ids : List Nat) (observed : List Text) :=
  if k.sorts then
    (∀ i, Pushed i 0 (ids.map (message k)) (writes i 0 (ids.map (message k)))) ∧
      ArraySort.Ordered textual ((ids.map (message k)).map boxed) (observed.map boxed)
  else ids.map (message k) = observed

theorem seen {ids : List Nat} (k : Kind) (same : ids.Perm k.agents) : Seen k ids (expected k) := by
  unfold Seen
  cases eq : k.sorts with
  | true =>
    have short : (ids.map (message k)).length ≤ 4 := by
      rw [List.length_map,same.length_eq]
      exact (bounded k).2
    exact ⟨fun i => pushes i (by rw [Nat.zero_add]; exact short),
      reordered (default_sort _) (mapped _ same)⟩
  | false => exact constant eq same

theorem boxed_injective {xs ys : List Text} (eq : xs.map boxed = ys.map boxed) :
    xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> first | rfl | cases eq
  | cons x xs ih =>
    cases ys with
    | nil => cases eq
    | cons y ys =>
      obtain ⟨h,t⟩ := List.cons.inj eq
      unfold boxed at h
      cases h
      exact congrArg _ (ih t)

theorem seen_iff {ids : List Nat} (same : ids.Perm k.agents) :
    Seen k ids reports ↔ reports = expected k := by
  constructor
  · intro ok
    have valid := seen k same
    unfold Seen at ok valid
    split at ok
    · rename_i branch
      rw [ite_eq_left branch] at valid
      exact boxed_injective (ok.2.unique valid.2)
    · rename_i branch
      rw [ite_eq_right branch] at valid
      exact ok.symm.trans valid
  · rintro rfl
    exact seen k same

end JsProof.Test262.AtomicBatch
