import Test262TypedViewWrite
import Test262TypedArrayIndexPlan

/-! Observable ToNumbers loop for a fixed or length-tracking view of
an updated block. Canonical hits read the packed bytes directly and
never consult a prototype, in either byte order. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.TypedViewObserve
open Values Objects TypedViewPlan TypedViewWrite
open TypedArrayIndex (Snapshot NoLookup)
open TypedArrays (Element)
open IteratorResize (Region Image Buffer)
open Resizable (Block)

def agree (r : Region) (s : Buffer) : Nat → List Nat → Bool
  | _,[] => true
  | i,v :: vs => decide (s.cell (r.offset+i) = v) && agree r s (i+1) vs

def check (r : Region) (s : Buffer) (xs : List Nat) :=
  decide (count r s = xs.length) && agree r s 0 xs

structure Loaded (a : Snapshot) (i v : Nat) : Prop where
  canonical : TypedArrayIndex.Classified (Assign.indexKey i) (.numeric (.ofNat i))
  valid : TypedArrayIndex.Valid a.record (.ofNat i) i
  fetched : a.descriptor (.ofNat i) = some (.fresh (a.value i))
  direct : NoLookup a (Assign.indexKey i) (a.descriptor (.ofNat i))
  result : ForOf.Resize.observed (a.value i) = some (.ofNat v)

inductive Collected (a : Snapshot) : Nat → List Nat → Prop where
  | nil : Collected a i []
  | more : Loaded a i v → Collected a (i+1) xs → Collected a i (v :: xs)

structure Observed (a : Snapshot) (xs : List Nat) : Prop where
  size : a.record.length.getD 0 = xs.length
  read : Collected a 0 xs

variable {r : Region} {s : Buffer} {e : Element} {le : Bool}
  {b : Block} {i : Nat} {xs : List Nat}

theorem loaded (x : Slot) (image : Image e le s b) (live : i < count r s) :
    Loaded (sample x r e le b) i (s.cell (r.offset+i)) := by
  have index := within live
  have small : i < 10 := Nat.lt_trans
    (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) index) (Nat.lt_of_le_of_lt image.bound (by decide))
  have tag := (TypedSearch.key_proof small).canonical
  have valid : TypedArrayIndex.Valid (sample x r e le b).record (.ofNat i) i :=
    available image small live x
  refine ⟨tag,valid,?_,TypedArrayIndex.no_lookup tag _,?_⟩
  · rw [Snapshot.descriptor,valid.run]
  · rw [Snapshot.value,address x r e le b s.size i]
    change ForOf.Resize.observed (ForOf.Resize.load e le (r.offset+i) b) = _
    rw [image.atIndex _ index]
    exact ForOf.Resize.number_of_scalar _ _

theorem collected (x : Slot) (image : Image e le s b)
    (size : i+xs.length = count r s) (ok : agree r s i xs = true) :
    Collected (sample x r e le b) i xs := by
  induction xs generalizing i with
  | nil => exact .nil
  | cons v vs ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    have live : i < count r s := by
      rw [← size,List.length_cons]
      exact Nat.succ_le_succ (Nat.le_add_right _ _)
    have step := loaded x image live
    rw [of_decide_eq_true head] at step
    apply Collected.more step
    apply ih _ tail
    rw [← size,List.length_cons,Nat.succ_add]; rfl

theorem observed (x : Slot) (image : Image e le s b) (ok : check r s xs = true) :
    Observed (sample x r e le b) xs := by
  obtain ⟨size,all⟩ := Bool.and_eq_true_iff.mp ok
  have len := of_decide_eq_true size
  have measured : (sample x r e le b).record.length = r.length s.size :=
    IteratorResize.measured image
  refine ⟨?_,collected x image ?_ all⟩
  · rw [measured]; exact len
  · rw [Nat.zero_add]; exact len.symm

/-- Changing the receiver identity preserves the bytes, region and
capacity. A separate full-range view can inspect an alias's writes. -/
def aliasView (owner : ObjectId) (a : Snapshot) : Snapshot :=
  {a with record := {a.record with id := owner}}

theorem observed_alias {a : Snapshot} (ok : Observed a xs) (owner : ObjectId) :
    Observed (aliasView owner a) xs := by
  refine ⟨ok.size,?_⟩
  have changeId : ∀ {i ys}, Collected a i ys → Collected (aliasView owner a) i ys := by
    intro i ys run
    induction run with
    | nil => exact .nil
    | more entry _ tail =>
      obtain ⟨tag,⟨precise,sign,bounds⟩,fetched,_,done⟩ := entry
      exact .more ⟨tag,⟨precise,sign,bounds⟩,fetched,TypedArrayIndex.no_lookup tag _,done⟩ tail
  exact changeId ok.read

end JsProof.Test262.TypedViewObserve
