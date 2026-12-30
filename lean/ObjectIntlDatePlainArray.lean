import ObjectIntlDatePlainLayout
import ObjectIntlDatePlainIteration

/-!
A materialized parts array owns dense indices to distinct part records. Its native values iterator visits them in order. Only type and value are accessed by the script. Additional source annotations on range parts are projected out.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.DatePlain
open Values (Text)
open Options (ascii field)
open ArrayJoin (item)
open Iteration.Indexed (Collected plain start)

def text (s : Text) := Value.primitive (.text s)
def record (e : Entry) : Object :=
  {properties := [(field "type",.fresh (text e.key.text)),(field "value",.fresh (text e.text))]}

def ids : Nat → List Entry → List Value
  | _,[] => []
  | k,_::xs => .object k::ids (k+1) xs

def heap (xs : List Entry) : Heap Unit :=
  ⟨ArrayJoin.Dense.array id (ids 1 xs)::xs.map record,()⟩

theorem length (xs) (k) : (ids k xs).length = xs.length := by
  induction xs generalizing k with
  | nil => rfl
  | cons x xs ih => exact congrArg Nat.succ (ih _)

theorem position {i : Nat} {e : Entry} {xs : List Entry} (seen : item xs i = some e)
    (k) : item (ids k xs) i = some (.object (k+i)) := by
  induction xs generalizing k i with
  | nil => cases seen
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i =>
      change item (ids (k+1) xs) i = _
      rw [ih seen,Nat.succ_add,Nat.add_succ]

theorem owned {i : Nat} {e : Entry} {xs : List Entry} (seen : item xs i = some e) :
    (Heap.mk (xs.map record) ()).node i = some (record e) := by
  induction xs generalizing i with
  | nil => cases seen
  | cons x xs ih =>
    cases i with
    | zero => cases seen;rfl
    | succ i => exact ih seen

def typeValue (h : Heap Unit) (i : Nat) (e : Entry) : Prop := ∀ call,
  Get call h (i+1) (field "type") (.object (i+1)) 1 (.normal (text e.key.text),h) ∧
  Get call h (i+1) (field "value") (.object (i+1)) 1 (.normal (text e.text),h)

def Indexed (h : Heap Unit) (xs : List Entry) := ∀ i e, item xs i = some e →
  (∀ call, Get call h 0 (Assign.indexKey i) (.object 0) 1 (.normal (.object (i+1)),h)) ∧
  typeValue h i e

structure Produced (xs : List Entry) : Prop where
  array : Arrays.literal none ((ids 1 xs).map some) = some (ArrayJoin.Dense.array id (ids 1 xs))
  indexed : Indexed (heap xs) xs
  visits : ∀ layout, ∃ z,
    Collected (Iteration.Indexed.plain layout) (start (heap xs) 0 .value) (ids 1 xs) z ∧
    z.cursor.source = none ∧ Indexed z.heap xs

theorem indices {xs} (small : xs.length ≤ Arrays.maxLength)
    {h : Heap Unit} (origin : h.node 0 = some (ArrayJoin.Dense.array id (ids 1 xs)))
    (live : ∀ i e, item xs i = some e → h.node (i+1) = some (record e)) :
    Indexed h xs := by
  intro i e seen
  have atIndex := position seen 1
  rw [Nat.add_comm 1 i] at atIndex
  have bound : (ids 1 xs).length ≤ Arrays.maxLength := by rw [length];exact small
  refine ⟨fun _ => ⟨_,.own origin (ArrayJoin.Dense.property id bound atIndex),.data⟩,?_⟩
  intro call
  exact ⟨⟨_,.own (live i e seen) rfl,.data⟩,⟨_,.own (live i e seen) rfl,.data⟩⟩

theorem produced {xs : List Entry} (small : xs.length ≤ Arrays.maxLength) : Produced xs := by
  have bound : (ids 1 xs).length ≤ Arrays.maxLength := by rw [length];exact small
  have origin : (heap xs).node 0 = some (ArrayJoin.Dense.array id (ids 1 xs)) := rfl
  refine ⟨?_,indices small origin (fun _ _ seen => owned seen),?_⟩
  · rw [Arrays.literal,List.length_map,ite_eq_left bound]
    rfl
  intro layout
  obtain ⟨z,visit,array,last⟩ := Iteration.Indexed.Literal.dense layout origin bound
  have same := Iteration.Indexed.Literal.passive_rows visit rfl
  exact ⟨z,visit,last,indices small array (fun _ _ seen => same _ _ (owned seen))⟩

end JsProof.Objects.Intl.DatePlain
