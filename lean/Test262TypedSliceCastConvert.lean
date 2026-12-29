import Test262TypedSetSameResizeSeed

/-!
ECMA-262 (2025) §23.2.3.27 step 14.h. In the differing-element-type
branch of a full slice, each iteration performs an indexed Get and a
strict indexed Set. Thread the current storage through these operations.
Separate stores make the source readable even after earlier Set calls.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSliceCast
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory address)
open ByteConversions (Column atIndex)
open TypedSpecies (Input original sourceBuffer outputBuffer resultId customId)
open TypedArrayIndex (Prepared Snapshot)
open DataViews (Bytes zeros)
open TypedArrays.Species (big)
open TypedArrayIndex (Filled region)
open TypedSetSameResize (OwnWrite exact)

def Reads (w : Witness) (le : Bool) (i : Nat) (xs : Column) (h : Bytes) :=
  ∀ j x, atIndex xs j = some x → (Snapshot.mk w le h).value (i+j) = .primitive x

def Gets (w : Witness) (le : Bool) (i : Nat) (x : Datum) (h : Bytes) :=
  ∀ (S : Type) (call : Calls S) (t : Heap S) (fuel : Nat),
    TypedArrayIndex.fetch call ⟨w,le,h⟩ t (Assign.indexKey i) (.object w.id) fuel =
      some (.normal (.primitive x),t)

inductive Cycle (a b : Witness) (le : Bool) : Nat → Column → Bytes → Bytes → Prop where
  | nil : Cycle a b le i [] h h
  | next : Gets a le i x h → OwnWrite b le i x h t → Cycle a b le (i+1) xs t k →
      Cycle a b le i (x::xs) h k

variable {a b : Witness} {le : Bool} {i n : Nat} {h t : Bytes} {xs : Column} {x : Datum}

theorem read_tail (one : Reads a le i (x::xs) h)
    (eq : ∀ j, t a.view.buffer j = h a.view.buffer j) :
    Reads a le (i+1) xs t := by
  intro j v found
  have old := one (j+1) v found
  rw [Nat.add_assoc,Nat.add_comm 1,←old]
  unfold Snapshot.value DataViews.Span.read
  apply congrArg
  apply DataViews.pack_congr
  exact fun _ _ => eq _

theorem converted (separate : a.view.buffer ≠ b.view.buffer)
    (input : a.length = some n) (output : b.length = some n) (small : n ≤ 10)
    (room : i+xs.length ≤ n) (before : Reads a le i xs h)
    (exactly : xs.all (exact b.view.element) = true) :
    ∃ k, Filled b le i xs h k ∧ Cycle a b le i xs h k ∧
      (∀ block, block ≠ b.view.buffer → ∀ j, k block j = h block j) := by
  induction xs generalizing i h with
  | nil => exact ⟨h,.nil,.nil,fun _ _ _ => rfl⟩
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true,exact,Bool.and_eq_true,decide_eq_true_eq] at exactly
    obtain ⟨⟨scalar,ok⟩,rest⟩ := exactly
    obtain ⟨word,nan,encode,decode⟩ := ByteConversions.compare_iff.mp ok
    have inside : i < n := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos _)) room
    let code := TypedSearch.key_proof (Nat.lt_of_lt_of_le inside small)
    have get : Gets a le i x h := by
      intro S call mem fuel
      have hit := (TypedArrayIndex.present (a:=⟨a,le,h⟩) code.canonical
        (code.valid _ _ input inside) mem fuel).2.2 call (.object a.id)
      have got := before 0 x rfl
      rw [Nat.add_zero] at got
      rw [got] at hit
      exact hit
    let t := (region b le i).write word h
    have set : OwnWrite b le i x h t := by
      intro S hook call mem
      apply TypedArrayWrite.indexed_iff.mpr
      exact ⟨_,code.canonical,.same rfl
        (.done (.scalar rfl scalar) (.hit (code.valid _ _ output inside) encode))⟩
    have store := (region b le i).stores word h
    have next : i+1+xs.length ≤ n := by
      rw [Nat.add_assoc,Nat.add_comm 1]
      exact room
    have tail : Reads a le (i+1) xs t :=
      read_tail before (fun j => store.outside _ j (.inl separate))
    obtain ⟨k,fill,cycle,kept⟩ := ih next tail rest
    exact ⟨k,.cons encode decode store fill,.next get set cycle,
      fun block outside j => (kept block outside j).trans (store.outside _ j (.inl outside))⟩
end JsProof.Test262.TypedSliceCast
