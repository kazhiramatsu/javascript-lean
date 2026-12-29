import ObjectIteratorZipDenseLanes
import ObjectIteratorIndexedData

/-!
Refine the pure per-column read to the shared Array Iterator machine.
The source condition is a real allocated array with own dense data
properties. The element selected after a successful read is independent
of every other allocation and of the array prototype's indexed values.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Iteration.Zip
open Values
open Assignment.Closing (Hooks Closed close close_iff)
open Keyed.Constructor (Reason)

variable {S : Type}

namespace Dense
open Indexed (Layout World)

def Stored (c : Column) (p : Layout) (h : Heap S) (id : ObjectId) : Prop :=
  c.items.length ≤ Arrays.maxLength ∧
    h.node id = some (Arrays.build (some p.array) c.items.length (c.items.map some))

theorem store {c : Column} {p : Layout} (h : Heap S)
    (small : c.items.length ≤ Arrays.maxLength) :
    let obj := Arrays.build (some p.array) c.items.length (c.items.map some)
    Stored c p (h.allocate obj).2 (h.allocate obj).1 := ⟨small,h.node_allocate _⟩

theorem Stored.preserved {c p id} {h : Heap S} (stored : Stored c p h id) (obj : Object) :
    Stored c p (h.allocate obj).2 id :=
  ⟨stored.1,Heap.allocate_preserves stored.2 obj⟩

private theorem slot (xs : List Value) (i : Nat) :
    Arrays.slot (xs.map some) i = atColumn xs i := by
  induction xs generalizing i with
  | nil => cases i <;> rfl
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

private theorem own {h : Heap S} {id obj k v w e f}
    (site : h.node id = some obj) (field : obj.own k = some (.data v w e f)) :
    Indexed.read h id k = some v := by
  have hit : Search h id k h.nodes.length (some ⟨id,.data v w e f⟩) := by
    cases size : h.nodes with
    | nil =>
      unfold Heap.node at site
      rw [size] at site
      cases id <;> cases site
    | cons => exact .own site field
  rw [Indexed.read,search_iff.mp hit]
  rfl

variable {c : Column} {p : Layout} {id i : Nat} {h : Heap S}

theorem Stored.size (stored : Stored c p h id) :
    Indexed.size h id = some c.items.length := by
  have field := own (k := Assign.lengthKey) (v := Indexed.number c.items.length)
    (w := true) (e := false) (f := false) stored.2 rfl
  rw [Indexed.size,field]
  change some (ArraySearch.toLength (ArraySearch.truncate (.ofNat c.items.length))) = _
  rw [ArraySearch.length_nat (Nat.le_trans stored.1 (by decide))]

theorem Stored.item (stored : Stored c p h id) (live : present i c = true) :
    Indexed.read h id (Assign.indexKey i) = some (read i c) := by
  have bound := Nat.lt_of_lt_of_le (present_iff.mp live) stored.1
  have cap : (c.items.map some).length ≤ Arrays.maxLength := by
    rw [List.length_map];exact stored.1
  apply own (w := true) (e := true) (f := true) stored.2
  rw [Arrays.build_slot _ _ cap bound,slot,read]
  rw [present] at live
  cases hit : atColumn c.items i <;> rw [hit] at live
  · cases live
  · rfl

def world (h : Heap S) (id i : Nat) : World S := ⟨h,⟨some id,.value,i⟩⟩

theorem Stored.item_step (stored : Stored c p h id) (live : present i c = true) :
    let w := world h id i
    Indexed.Step (Indexed.plain p) w
      (Indexed.emit p (Indexed.advance w i) (read i c) false) := by
  have cap : c.items.length ≤ ArraySearch.limit := Nat.le_trans stored.1 (by decide)
  apply Indexed.Step.emit (a := id) (u := world h id i) rfl _ cap (present_iff.mp live)
  · apply Indexed.Selected.value
    change (Indexed.read h id (Assign.indexKey i)).map _ = _
    rw [stored.item live]; rfl
  · change (Indexed.size h id).map _ = _
    rw [stored.size];rfl

theorem Stored.done_step (stored : Stored c p h id) (absent : present i c = false) :
    let w := world h id i
    Indexed.Step (Indexed.plain p) w (Indexed.finish p (Indexed.stopped w)) := by
  have cap : c.items.length ≤ ArraySearch.limit := Nat.le_trans stored.1 (by decide)
  have late : c.items.length ≤ i := Nat.le_of_not_lt fun lt =>
    Bool.false_ne_true (absent.symm.trans (present_iff.mpr lt))
  apply Indexed.Step.exhausted (a := id) rfl _ cap late
  change (Indexed.size h id).map _ = _
  rw [stored.size];rfl

end Dense

end JsProof.Objects.Iteration.Zip
