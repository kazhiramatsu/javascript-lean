import ObjectIntlCollatorSortDense

/-!
A fresh full-range slice and two in-place stable sorts. Only own data
reads and ordinary unmodified Array species are considered. The equality
compares final indexed observations, not the two distinct object identities.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.CollatorSort
open ArraySort ArraySort.Dense
open ArrayCallback.Dense (buffer data base)

variable {S : Type} {h : Heap S} {i : Nat}
  {o p : Order} {domain xs : List Value}

structure Observations (call : Calls S) (h : Heap S) (i : Nat) (xs : List Value) : Prop where
  length : (base call).get h i Assign.lengthKey =
    some (.normal (ArrayCallback.indexValue xs.length),h)
  indices : ∀ j x, Arrays.slot (xs.map some) j = some x →
    (base call).has h i (Assign.indexKey j) = some (.normal true,h) ∧
    (base call).get h i (Assign.indexKey j) = some (.normal x,h)

theorem View.reads (call : Calls S) (v : View h i xs) : Observations call h i xs := by
  obtain ⟨obj,node,len,_⟩ := v.shape.2
  refine ⟨(data call node len).2,?_⟩
  intro j x hit
  obtain ⟨q,atI,val⟩ := v.cell hit
  exact data call atI val

/-- Ordinary full slice of a dense array, no constructor/species overrides. -/
def copy (proto : ObjectId) (h : Heap S) (xs : List Value) :=
  (h.allocate (buffer (some proto) xs)).2

structure Pair (call : Calls S) (proto ref actual i : Nat) (o p : Order)
    (domain xs ys : List Value) (h t : Heap S) : Prop where
  source : Observations call h i xs
  distinct : i ≠ h.nodes.length
  copied : Observations call (copy proto h xs) h.nodes.length xs
  first : Sorted o domain xs ys
  second : Sorted p domain xs ys
  same : ∀ us vs, Sorted o domain xs us → Sorted p domain xs vs → us = vs
  steps : ∃ u, Executes (ops call ref (key o domain)) (copy proto h xs)
      (request h.nodes.length ref) (.normal (.object h.nodes.length),u) xs.length ∧
    View u i xs ∧ Executes (ops call actual (key p domain)) u
      (request i actual) (.normal (.object i),t) xs.length
  expected : Observations call t h.nodes.length ys
  observed : Observations call t i ys

theorem pair (call : Calls S) (proto ref actual : Nat) (v : View h i xs)
    (perm : xs.Perm domain) (agree : Agrees o p domain) :
    ∃ ys t, Pair call proto ref actual i o p domain xs ys h t ∧
      View t i ys ∧ ys.Perm domain := by
  obtain ⟨q,node,_⟩ := v.shape.2
  have ne : i ≠ h.nodes.length := Nat.ne_of_lt (Heap.node_lt node)
  have src : View (copy proto h xs) i xs :=
    v.keep ((Heap.allocate_preserves node _).trans node.symm)
  have dst : View (copy proto h xs) h.nodes.length xs :=
    bufferView (proto:=some proto) (Heap.node_allocate _ _) v.shape.1
  obtain ⟨ys,first⟩ := existsSort o domain xs
  have second := transfer first perm agree
  obtain ⟨u,step1,sorted1,frame1⟩ := execute call ref dst first
  have still := src.keep (frame1.1 i ne)
  obtain ⟨t,step2,sorted2,frame2⟩ := execute call actual still second
  have final := sorted1.keep (frame2.1 h.nodes.length (fun eq => ne eq.symm))
  exact ⟨ys,t,⟨v.reads call,ne,dst.reads call,first,second,
    fun _ _ a b => unique a b perm agree,⟨u,step1,still,step2⟩,final.reads call,
    sorted2.reads call⟩,sorted2,(Ordered.perm second).trans perm⟩

end JsProof.Objects.Intl.CollatorSort
