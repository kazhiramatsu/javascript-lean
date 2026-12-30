import Test262IntlDurationStylesRealm

/-!
Preserve every data read and the ordered enumerable keys, including OrdinaryObjectCreate and a dense Object.keys array. The arbitrary locale and numbering system are not inputs to any of the style comparisons.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDurationStyles
open Values Objects


open Intl.Duration (Store)
open Intl.Duration.Styles
open Intl.ResultTable (Readable factory Good)
open Objects.Enumerate (spelling)

variable {x : Bag} {two : Bool} {s : Slots} {a : Answer}

def returned (x : Bag) (s : Slots) (locale numbers : Text) :=
  ((atOptions x).allocate (s.object locale numbers)).2

theorem listed {h out : Store} {i} {ks : List Text} (good : Good ks)
    (made : Enumerate.Created factory h (ks.map spelling) i out) :
    Readable out i (ks.map spelling) := by
  obtain ⟨o,node,actual⟩ := made.shape
  have size : (ks.map spelling).length ≤ Arrays.maxLength := by
    rw [List.length_map]; exact good.fits
  rw [Arrays.literal,List.length_map,ite_eq_left size] at actual
  cases actual
  exact Iteration.Indexed.Literal.dense _ node size

structure Returned (h : Store) (i : ObjectId) (s : Slots) (locale numbers : Text) : Prop where
  node : h.node i = some (s.object locale numbers)
  field : ∀ k, unbound k = true → Intl.ResultField.Visible h i k (s.project k)
  keys : ∀ call, ∃ out j,
    Enumerate.Enumerates (Enumerate.ordinary factory call Assign.noBox) h
      (.enumerable .keys) (.object i) out ∧
    out.result = .normal j ∧ Readable out.heap j (s.names.map spelling)

theorem visible (choice : Chosen (object x) two a) (end_ : a.result = .ok s)
    (locale numbers : Text) :
    Returned (returned x s locale numbers) (atOptions x).nodes.length s locale numbers := by
  have node := Heap.node_allocate (atOptions x) (s.object locale numbers)
  have good := eligible choice end_
  refine ⟨node,fun k ok => observation ok (Heap.allocate_preserves (stable x).root _) node,?_⟩
  intro call
  obtain ⟨out,j,trace,finish,build⟩ := good.visible (fill:=s.payload locale numbers)
    node factory call Assign.noBox
  exact ⟨out,j,trace,finish,listed good build⟩

structure Success (q : Request) (x : Bag) (two : Bool) (s : Slots) : Prop where
  init : Allocated q
  inputs : Observed (atOptions x) optionsId (object x) two ⟨Intl.Options.names .duration,.ok s⟩
  method : Called x
  fresh : (atOptions x).node (atOptions x).nodes.length = none
  output : ∀ locale numbers,
    Returned (returned x s locale numbers) (atOptions x).nodes.length s locale numbers

theorem success (q : Request) (ok : resolve (object x) two = some a) (end_ : a.result = .ok s) :
    Success q x two s := by
  have choice := resolved ok
  have order := (full choice end_).2
  refine ⟨allocated q,?_,called _,Heap.allocate_fresh _ {},visible choice end_⟩
  rw [← order,← end_]
  exact options ok

end JsProof.Test262.IntlDurationStyles
