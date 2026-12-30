import ObjectArrayDenseMap

/-!
Run the two map calls in sequence. Every index of each array has
the same data value, and the first result is preserved by the second map.
Use the projection to arrays, where the two callbacks are opaque, distinct
function identities that share an extensional value-to-text interpretation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.SubclassMethod
open ArrayCallback.Dense (buffer)
open ArrayCallback.DenseMap
open Arrays (slot maxLength)
variable {S : Type} {h t : Heap S} {i r : ObjectId} {p : Option ObjectId} {xs : List Value}

def maps (call : Calls S) (h : Heap S) (i a b : ObjectId) (f : Value → Value)
    (p : Option ObjectId) (xs : List Value) :=
  ∃ t u, Mapped call h t i a f p xs ∧ Mapped call t u i b f p xs ∧
    h.nodes.length ≠ t.nodes.length ∧
    Filled u h.nodes.length 0 (xs.map f) ∧
    (∀ k, k < xs.length → ∃ x, field u h.nodes.length k = some (.fresh x) ∧
      field u t.nodes.length k = some (.fresh x))

theorem hit {k} (ok : k < xs.length) : ∃ x, slot (xs.map some) k = some x := by
  induction xs generalizing k with
  | nil => exact False.elim (Nat.not_lt_zero _ ok)
  | cons y ys ih =>
    cases k with
    | zero => exact ⟨y,rfl⟩
    | succ k => exact ih (Nat.lt_of_succ_lt_succ ok)

theorem mapped (call : Calls S) (a b : ObjectId) (f : Value → Value)
    (node : h.node i = some (buffer p xs)) (bound : xs.length ≤ maxLength) :
    maps call h i a b f p xs := by
  obtain ⟨t,left⟩ := execute call a f node bound
  obtain ⟨u,right⟩ := execute call b f (left.original.2 i _ node) bound
  obtain ⟨o,got,_⟩ := left.shape
  have keep := (right.original.2 _ _ got).trans got.symm
  have same : Filled u h.nodes.length 0 (xs.map f) := by
    intro j x atJ
    rw [field,keep]
    exact left.output j x atJ
  refine ⟨t,u,left,right,?_,same,?_⟩
  · intro eq
    rw [eq,right.fresh] at got
    cases got
  · intro j lt
    obtain ⟨x,seen⟩ := hit (xs:=xs.map f) (by rw [List.length_map];exact lt)
    have l := same j x seen
    have r' := right.output j x seen
    rw [Nat.zero_add] at l r'
    exact ⟨x,l,r'⟩

end JsProof.Objects.Intl.SubclassMethod
