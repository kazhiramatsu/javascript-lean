import ObjectIntlNumberSpanTemplate
import ObjectIntlListReadback

/-!
Create the actual result before the reference array literal. Reserve
each dense array with its final references, then populate distinct
ordinary records. No user code runs during those allocations.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.NumberSpan
open Values (Text)
open Options (field)
open ArrayJoin (item)
open ListParts (packed Seen)
open Assign (indexKey lengthKey)

def textValue (x : Text) := Value.primitive (.text x)

def entry (p : Item) : Object :=
  {prototype:=some 0,properties:=[
    (field "type",.fresh (textValue p.kind)),
    (field "value",.fresh (textValue p.value)),
    (field "source",.fresh (textValue p.origin.name))]}

def refs : Nat → List Item → List Value
  | _,[] => []
  | n,_::ps => .object n::refs (n+1) ps

theorem count (id : Nat) (ps : List Item) : (refs id ps).length = ps.length := by
  induction ps generalizing id with
  | nil => rfl
  | cons p ps ih => exact congrArg Nat.succ (ih _)

theorem lookup {ps : List Item} {k p} (hit : item ps k = some p) (id : ObjectId) :
    item (refs id ps) k = some (.object (id+k)) := by
  induction ps generalizing k id with
  | nil => cases hit
  | cons q ps ih =>
    cases k with
    | zero => rfl
    | succ n =>
      rw [refs,item,Nat.add_succ id n,← Nat.succ_add]
      exact ih hit _

variable {S : Type}

def populate (h : Heap S) : List Item → Heap S
  | [] => h
  | p::ps => populate (h.allocate (entry p)).2 ps

def buffer (n : Nat) (ps : List Item) := packed 1 (refs (n+1) ps)
def create (h : Heap S) (ps : List Item) :=
  populate (h.allocate (buffer h.nodes.length ps)).2 ps

theorem size (h : Heap S) (ps : List Item) :
    (populate h ps).nodes.length = h.nodes.length + ps.length := by
  induction ps generalizing h with
  | nil => rfl
  | cons p ps ih =>
    rw [populate,ih,List.length_cons,Nat.add_succ,← Nat.succ_add]
    exact congrArg (· + ps.length) (show (h.allocate (entry p)).2.nodes.length = h.nodes.length+1
      from List.length_append)

theorem allocated (h : Heap S) (ps : List Item) :
    (create h ps).nodes.length = h.nodes.length + 1 + ps.length := by
  rw [create,size]
  exact congrArg (· + ps.length) (show (h.allocate (buffer h.nodes.length ps)).2.nodes.length = h.nodes.length+1
    from List.length_append)

theorem earlier {h : Heap S} {i o} (old : h.node i = some o) (ps : List Item) :
    (populate h ps).node i = some o := by
  induction ps generalizing h with
  | nil => exact old
  | cons p ps ih => exact ih (Heap.allocate_preserves old _)

theorem keep {h : Heap S} {i o} (old : h.node i = some o) (ps : List Item) :
    (create h ps).node i = some o := earlier (Heap.allocate_preserves old _) ps

theorem located (h : Heap S) {k p ps} (hit : item ps k = some p) :
    (populate h ps).node (h.nodes.length+k) = some (entry p) := by
  induction ps generalizing h k with
  | nil => cases hit
  | cons q ps ih =>
    cases k with
    | zero =>
      cases hit
      exact earlier (Heap.node_allocate h _) ps
    | succ n =>
      rw [populate,Nat.add_succ,← Nat.succ_add,
        ← show (h.allocate (entry q)).2.nodes.length = h.nodes.length.succ from List.length_append]
      exact ih _ (k:=n) hit

structure Created (a : Nat) (ps : List Item) (h : Heap S) : Prop where
  receiver : h.node a = some (buffer a ps)
  values : ∀ k p, item ps k = some p → h.node (a+1+k) = some (entry p)

theorem created (h : Heap S) (ps : List Item) :
    Created h.nodes.length ps (create h ps) := by
  refine ⟨earlier (Heap.node_allocate _ _) ps,?_⟩
  intro k p hit
  have placed := located (h.allocate (buffer h.nodes.length ps)).2 hit
  rw [show (h.allocate (buffer h.nodes.length ps)).2.nodes.length = h.nodes.length+1
    from List.length_append] at placed
  exact placed

theorem index {h : Heap S} {ps : List Item} {k p a}
    (arr : h.node a = some (buffer a ps)) (small : ps.length ≤ Arrays.maxLength)
    (hit : item ps k = some p) : Seen h a (indexKey k) (.object (a+1+k)) := by
  have enough : (refs (a+1) ps).length ≤ Arrays.maxLength := by rw [count];exact small
  exact fun _ => ⟨_,.own arr (ListParts.slot enough (lookup hit _)),.data⟩

theorem length {h : Heap S} {ps : List Item} {a}
    (arr : h.node a = some (buffer a ps)) :
    Seen h a lengthKey (ArrayCallback.indexValue ps.length) := by
  rw [← count (a+1) ps]
  exact fun _ => ⟨_,.own arr (by rfl),.data⟩

end JsProof.Objects.Intl.NumberSpan
