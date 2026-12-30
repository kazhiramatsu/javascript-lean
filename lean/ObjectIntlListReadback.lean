import ObjectIntlPartsArray
import ObjectArrayJoinDense

/-!
Read every result slot produced by CreateArrayFromList in the final
heap. Each part has an own type and value field, and the packed array
is distinct from all its element records.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.ListParts
open ArrayJoin (item)
open Options (field)
open Assign (lengthKey indexKey)
open Values (Text)
variable {S : Type} {o : Object} {proto i j : ObjectId} {ps : Parts}
  {p : Part} {h u : Heap S} {xs : List Value} {n : Nat}

theorem Wrote.cell (done : Wrote proto ps h xs u) (stable : h.node i = some o)
    (visible : item ps n = some p) :
    ∃ id, item xs n = some (.object id) ∧ id ≠ i ∧ u.node id = some (record proto p) := by
  induction done generalizing n with
  | empty => cases visible
  | @next heap id part t tail values final fresh step rest ih =>
    cases step
    cases n with
    | zero =>
      cases visible
      refine ⟨_,rfl,?_,rest.kept (Heap.node_allocate ..)⟩
      intro bad
      rw [bad] at fresh
      rw [stable] at fresh
      cases fresh
    | succ k => exact ih (Heap.allocate_preserves stable _) visible

theorem slot {arrayProto : ObjectId} {x : Value} (small : xs.length ≤ Arrays.maxLength)
    (hit : item xs n = some x) :
    (packed arrayProto xs).own (indexKey n) = some (.fresh x) := by
  obtain ⟨bound,eq⟩ := ArrayJoin.Dense.slot id hit
  have count : (xs.map some).length ≤ Arrays.maxLength := by
    rw [List.length_map]; exact small
  rw [packed,Arrays.build_slot _ _ count (Nat.lt_of_lt_of_le bound small)]
  rw [show Arrays.slot (xs.map some) n = some x from eq]
  rfl

def Seen (u : Heap S) (i : ObjectId) (k : Key) (v : Value) :=
  ∀ call, Get call u i k (.object i) 1 (.normal v,u)

structure Readback (u : Heap S) (i : ObjectId) (ps : Parts) : Prop where
  size : Seen u i lengthKey (.primitive (.number (.ofNat ps.length)))
  all : ∀ j part, item ps j = some part → ∃ id, id ≠ i ∧
    Seen u i (indexKey j) (.object id) ∧
    Seen u id (field "type") (.primitive (.text part.kind)) ∧
    Seen u id (field "value") (.primitive (.text part.value))

theorem readback (a b : ObjectId) (h : Heap S) (small : ps.length ≤ Arrays.maxLength) :
    ∃ t, create a b h ps = some (.normal (.object h.nodes.length),t) ∧ Readback t h.nodes.length ps := by
  obtain ⟨xs,u,w,_,_,out,node⟩ := created a b (h:=h) small
  refine ⟨_,out,?_,?_⟩
  · intro call
    have size : (packed b xs).own lengthKey = some (Arrays.lengthDesc ps.length true) := by
      rw [← w.size]; rfl
    exact ⟨_,.own node size,.data⟩
  · intro j p hit
    obtain ⟨id,lookup,ne,recorded⟩ := w.cell (Heap.node_allocate ..) hit
    have stayed := (Heap.node_setNode_other u ne (packed b xs)).trans recorded
    exact ⟨_,ne,fun _ => ⟨_,.own node (slot (w.size.symm ▸ small) lookup),.data⟩,
      fun _ => ⟨_,.own stayed (by rfl),.data⟩,
      fun _ => ⟨_,.own stayed (by rfl),.data⟩⟩

end JsProof.Objects.Intl.ListParts
