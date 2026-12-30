import ObjectArraySortDenseRun

/-!
A complete dense slice uses the same values at all indices. A total
preorder on finitely many input strings admits integer ranks, including ties.
The proof deliberately leaves the comparator call schedule unspecified.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.SubclassMethod
open ArrayCallback.Dense (buffer)
open ArraySort (Keyer Ordered Executes)
open ArraySort.Dense
open Arrays (maxLength)
variable {S : Type} {h : Heap S} {i : Nat} {p : Option ObjectId} {xs : List Value}

def key (rank : Value → Int) : Keyer := fun x => some (.numeric (rank x))
theorem orderExists (rank : Value → Int) (xs : List Value) :
    ∃ ys, Ordered (key rank) xs ys := by
  have ok : ∀ n, ∃ ys, ArraySort.decorate (key rank) n xs = some ys := by
    intro n
    induction xs generalizing n with
    | nil => exact ⟨[],rfl⟩
    | cons x xs ih =>
      obtain ⟨ys,e⟩ := ih (n+1)
      refine ⟨⟨.numeric (rank x),n,x⟩ :: ys,?_⟩
      rw [ArraySort.decorate,key]
      dsimp only [Bind.bind,Option.bind]
      rw [e]
      rfl
  obtain ⟨ys,e⟩ := ok 0
  refine ⟨(ArraySort.order ys).map ArraySort.Entry.value,ArraySort.sorted_iff.mp ?_⟩
  rw [ArraySort.sorted,e]
  rfl

def sorts (call : Calls S) (h : Heap S) (i a b : ObjectId) (rank : Value → Int)
    (p : Option ObjectId) (xs : List Value) :=
  let u := (h.allocate (buffer p xs)).2
  ∃ t v ys, i ≠ h.nodes.length ∧ Ordered (key rank) xs ys ∧
    Executes (ops call a (key rank)) u (request h.nodes.length a)
      (.normal (.object h.nodes.length),t) xs.length ∧
    Executes (ops call b (key rank)) t (request i b) (.normal (.object i),v) xs.length ∧
    Shape v i xs.length ∧ Filled v h.nodes.length 0 ys ∧ Filled v i 0 ys ∧
    ∀ j, j < xs.length → ∃ x, field v h.nodes.length j = some (.fresh x) ∧
      field v i j = some (.fresh x)

theorem sorted (call : Calls S) (a b : ObjectId) (rank : Value → Int)
    (node : h.node i = some (buffer p xs)) (bound : xs.length ≤ maxLength) :
    sorts call h i a b rank p xs := by
  have diff : i ≠ h.nodes.length := by
    intro eq
    have fresh : h.node h.nodes.length = none := h.allocate_fresh (buffer p xs)
    rw [eq,fresh] at node
    cases node
  obtain ⟨ys,chosen⟩ := orderExists rank xs
  obtain ⟨t,first,_,saved,left⟩ := execute call a (h.node_allocate (buffer p xs)) bound chosen
  have second := (saved.1 i diff).trans (Heap.allocate_preserves node (buffer p xs))
  obtain ⟨v,last,shape,frame,right⟩ := execute call b second bound chosen
  have same : Filled v h.nodes.length 0 ys := by
    intro j x atJ
    rw [field,frame.1 _ (Ne.symm diff)]
    exact left j x atJ
  refine ⟨t,v,ys,diff,chosen,first,last,shape,same,right,?_⟩
  intro j lt
  obtain ⟨x,seen⟩ := dense_slot (xs:=ys) (by rw [chosen.length];exact lt)
  have l := same j x seen
  have r := right j x seen
  rw [Nat.zero_add] at l r
  exact ⟨x,l,r⟩

end JsProof.Objects.Intl.SubclassMethod
