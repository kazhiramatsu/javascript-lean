import ObjectIntlDurationCapacity
import ObjectIntlListReadback
import ObjectIntlResultField

/-!
Allocate the result records in order after reserving an ArrayCreate(0) object. The ListFormat result proof already supplies the dense array slot law. Here a part can also have an own unit field.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Duration.Render
namespace Rows
open Options (field)
open ArrayJoin (item)
open ListParts (packed blank Preserved)

def unitEntry (p : DisplayPart) := p.unit.map (fun s => Value.primitive (.text s))

def record (p : DisplayPart) : Object :=
  {prototype:=some 0,properties:=[
    (field "type",.fresh (.primitive (.text p.kind))),
    (field "value",.fresh (.primitive (.text p.value)))] ++
      (match unitEntry p with
       | some v => [(field "unit",.fresh v)]
       | none => [])}

theorem unit (p : DisplayPart) : (record p).own (field "unit") =
    (unitEntry p).map Descriptor.fresh := by
  rw [record]
  cases unitEntry p <;> rfl

variable {S : Type}

inductive Write : Bucket → Heap S → List Value → Heap S → Prop where
  | nil : Write [] h [] h
  | next : Write ps (h.allocate (record p)).2 xs u →
      Write (p::ps) h (.object h.nodes.length::xs) u

variable {h u : Heap S} {ps : Bucket} {xs : List Value}
  {p : DisplayPart} {i : ObjectId} {n : Nat} {o : Object}

theorem written (h : Heap S) (ps : Bucket) : ∃ xs u, Write ps h xs u := by
  induction ps generalizing h with
  | nil => exact ⟨_,_,.nil⟩
  | cons p ps ih =>
    obtain ⟨_,_,rest⟩ := ih (h.allocate (record p)).2
    exact ⟨_,_,.next rest⟩

theorem Write.preserves (w : Write ps h xs u) : Preserved h u := by
  induction w with
  | nil => exact ⟨rfl, fun _ _ => id⟩
  | next _ ih => exact ⟨ih.1,fun _ _ hit => ih.2 _ _ (Heap.allocate_preserves hit _)⟩

theorem Write.size (w : Write ps h xs u) : xs.length = ps.length := by
  induction w with
  | nil => rfl
  | next _ ih => exact congrArg Nat.succ ih

theorem Write.fresh (w : Write ps h xs u) (hit : item ps n = some p) :
    ∃ id, item xs n = some (.object id) ∧ h.node id = none ∧ u.node id = some (record p) := by
  induction w generalizing n with
  | nil => cases hit
  | @next _ _ _ a heap rest ih =>
    cases n with
    | zero =>
      cases hit
      exact ⟨_,rfl,Heap.allocate_fresh heap (record p),rest.preserves.2 _ _ (Heap.node_allocate ..)⟩
    | succ j =>
      obtain ⟨i,eq,old,new⟩ := ih (n:=j) hit
      refine ⟨i,eq,?_,new⟩
      cases before : heap.node i with
      | none => rfl
      | some b =>
        rw [Heap.allocate_preserves before (record a)] at old
        cases old

structure Created (h : Heap S) (ps : Bucket) (i : ObjectId) (u : Heap S) : Prop where
  fresh : h.node i = none
  preserve : Preserved h u
  built : ∃ xs t, Write ps (h.allocate (blank 1)).2 xs t ∧
    Arrays.literal (some 1) (xs.map some) = some (packed 1 xs) ∧
    u = t.setNode i (packed 1 xs) ∧ u.node i = some (packed 1 xs)
  id : i = h.nodes.length

theorem create (h : Heap S) (small : ps.length ≤ Arrays.maxLength) :
    ∃ u, Created h ps h.nodes.length u := by
  obtain ⟨xs,t,w⟩ := written (h.allocate (blank 1)).2 ps
  have no : h.node h.nodes.length = none := Heap.allocate_fresh h (blank 1)
  have count : xs.length ≤ Arrays.maxLength := w.size.symm ▸ small
  refine ⟨t.setNode h.nodes.length (packed 1 xs),no,⟨w.preserves.1,?_⟩,⟨xs,t,w,?_,rfl,Heap.node_setNode
    (w.preserves.2 _ _ (Heap.node_allocate _ _)) _⟩,rfl⟩
  · intro i o hit
    have ne : i ≠ h.nodes.length := by
      intro eq;rw [eq,no] at hit;cases hit
    rw [Heap.node_setNode_other _ ne]
    exact w.preserves.2 _ _ (Heap.allocate_preserves hit _)
  · rw [Arrays.literal,List.length_map,ite_eq_left count];rfl

end Rows

end JsProof.Objects.Intl.Duration.Render
