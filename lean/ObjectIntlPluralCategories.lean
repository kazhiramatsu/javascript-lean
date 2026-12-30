import ObjectIntlInfoEntries

/-!
ECMA-402 (2026) §17, resolvedOptions and PluralRuleSelect.
This is a projection to the observed pluralCategories slot of the
options object. The set of supported categories can vary. Each call
on a given receiver uses the same order and allocates a fresh array.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Plural
open Values (Text)
open Options (field ascii)
open Canonical (output)

inductive Category where
  | zero | one | two | few | many | other
  deriving Repr, DecidableEq, Lean.ToExpr

def Category.text : Category → Text
  | .zero => ascii "zero"
  | .one => ascii "one"
  | .two => ascii "two"
  | .few => ascii "few"
  | .many => ascii "many"
  | .other => ascii "other"

def all := [Category.zero,.one,.two,.few,.many,.other]

structure Supported where
  accepts : Category → Bool
  hasValue : ∃ c, accepts c = true

def Supported.selected (s : Supported) := all.filter s.accepts
def Supported.labels (s : Supported) := s.selected.map Category.text

theorem membership (c : Category) : c ∈ all := by
  cases c <;> decide

theorem Supported.nonempty (s : Supported) : s.selected ≠ [] := by
  obtain ⟨c,h⟩ := s.hasValue
  have ok : c ∈ s.selected := List.mem_filter.mpr ⟨membership c,h⟩
  intro absent
  rw [absent] at ok
  cases ok

theorem Supported.bound (s : Supported) : s.labels.length ≤ Arrays.maxLength := by
  rw [Supported.labels,List.length_map]
  exact Nat.le_trans (List.length_filter_le s.accepts all) (show all.length ≤ Arrays.maxLength by decide)

variable {S : Type}

def name := field "pluralCategories"
def hole (p : ObjectId) : Object := {prototype:=some p}
def result (p i : ObjectId) := (hole p).put name (.fresh (.object i))
def atArray (h : Heap S) (p : ObjectId) := (h.allocate (hole p)).2.nodes.length
def finish (s : Supported) (p a : ObjectId) (h : Heap S) : Heap S :=
  let (i,t) := h.allocate (hole p)
  let (j,u) := t.allocate (output a s.labels)
  u.setNode i (result p j)

structure Produced (s : Supported) (p a : ObjectId) (h : Heap S) : Prop where
  fresh : h.node h.nodes.length = none
  array : Canonical.Created a (h.allocate (hole p)).2 s.labels
  own : (finish s p a h).node h.nodes.length = some (result p (atArray h p))
  payload : (finish s p a h).node (atArray h p) = some (output a s.labels)
  get : ∀ call, Get call (finish s p a h) h.nodes.length name (.object h.nodes.length)
    1 (.normal (.object (atArray h p)),finish s p a h)
  keep : ∀ k o, h.node k = some o → (finish s p a h).node k = some o

theorem later (h : Heap S) (p : ObjectId) : atArray h p ≠ h.nodes.length := by
  rw [atArray,Heap.allocate]
  dsimp only
  rw [List.length_append]; exact Nat.succ_ne_self _

theorem produced (h : Heap S) (p a : ObjectId) (s : Supported) : Produced s p a h := by
  have own : (finish s p a h).node h.nodes.length = some (result p (atArray h p)) :=
    Heap.node_setNode (Heap.allocate_preserves (Heap.node_allocate h _) _) _
  refine ⟨Heap.allocate_fresh h (hole p),Canonical.created _ _ s.bound,own,?_,?_,?_⟩
  · exact (Heap.node_setNode_other _ (later h p) _).trans (Heap.node_allocate _ _)
  · exact fun _ => ⟨_,.own own (Object.own_put _ _ _),.data⟩
  · intro k o hit
    exact (Heap.node_setNode_other _ (Nat.ne_of_lt (Heap.node_lt hit)) _).trans
      (Heap.allocate_preserves (Heap.allocate_preserves hit _) _)

theorem distinct (h : Heap S) (s : Supported) (p a : ObjectId) :
    atArray h p ≠ atArray (finish s p a h) p := by
  have seen := Heap.allocate_preserves (produced h p a s).payload (hole p)
  have absent : ((finish s p a h).allocate (hole p)).2.node (atArray (finish s p a h) p) =
      none := Heap.allocate_fresh _ {}
  intro same
  rw [same,absent] at seen
  cases seen

end JsProof.Objects.Intl.Plural
