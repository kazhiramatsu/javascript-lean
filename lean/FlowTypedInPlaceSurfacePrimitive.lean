import FlowTypedInPlaceSurfaceOverride
import FlowTypedSortOrder

/-! A permitted pair is always decorated on both sides. At every
query the comparison reduces to a completed plan, independently of
the function supplied for conversion. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedInPlaceSurfaceComposition
open TypedInPlaceSurface
open TypedArrayFamily (Family Factory Features)
open Objects (Calls Heap Key)
open Objects.TypedArrays (Element Witness)
open Values (Datum)
open ByteConversions (Column)
open Flow.Linear (Code)
open DataViewFlow (Trace)
variable {family : Family} {e : Element} {f : Factory} {le : Bool} {i j n : Nat}
  {s t : Objects.DataViews.History} {w : Witness} {v : Fields} {x : Datum} {xs ys : Column}
open Objects.TypedArrays.Order (Query InOrder Allowed bound)
open TypedArrayStates (target)
open TypedInPlaceSurface.Override (after)
open TypedSortComposition (create create_iff Opened opened_iff sorted_iff)

theorem no_fallback {key : Objects.ArraySort.Keyer} {queries : List Query}
    (sorted : InOrder key xs ys) (legal : Allowed xs queries)
    {q : Query} (hit : q ∈ queries) :
    ∃ b, ∀ (S : Type) (user : Query → Code S Bool),
      Flow.TypedSortQueries.step key user q = .done b := by
  obtain ⟨_,_,built,_⟩ := sorted
  obtain ⟨x,left⟩ := bound built (legal q hit).1
  obtain ⟨y,right⟩ := bound built (legal q hit).2
  refine ⟨Objects.ArraySort.le x y,?_⟩
  intro S user
  rw [Flow.TypedSortQueries.step,left,right]

def Sorted (family : Family) (xs ys : Column) (e : Element) (f : Factory) (le : Bool) :=
  let w := TypedColumn.witness true xs e f
  let q := ((TypedColumn.input true xs).sample e).request
  let cmp := TypedSort.Comparator.omitted
  Opened cmp (q.layout e f) (q.capacity e) ∧
  ∃ raw s t, Trace (create true xs e f le) () (raw,s) () ∧
    TypedSortComposition.Sorted w le cmp raw ys s t (.normal target) ∧
    (∀ pick, Objects.DataViews.Admits pick t →
      TypedStorage.Image (TypedSort.snap w le t pick) ys) ∧
    ∀ queries, Allowed raw queries → ∃ answers,
      Flow.TypedSortQueries.Trace (cmp.keyer w.view.element) (conversion family)
        queries (after family) answers (after family)

theorem sort_iff : Sorted family xs ys e f le ↔ Override.Sorted family xs ys e f le := by
  unfold Sorted Override.Sorted
  dsimp only
  constructor
  · rintro ⟨openRun,raw,start,last,built,ran,seen,all⟩
    refine ⟨opened_iff.mp openRun,raw,start,last,create_iff.mp built,sorted_iff.mp ran,
      fun p a => TypedStorage.image_iff.mp (seen p a),?_⟩
    intro queries inside
    obtain ⟨answers,steps⟩ := all queries inside
    exact ⟨answers,(Flow.TypedSortQueries.trace_iff (converts family)).mp steps⟩
  · rintro ⟨start,raw,s,t,made,done,img,all⟩
    refine ⟨opened_iff.mpr start,raw,s,t,create_iff.mpr made,sorted_iff.mpr done,
      fun p a => TypedStorage.image_iff.mpr (img p a),?_⟩
    intro queries inside
    obtain ⟨answers,steps⟩ := all queries inside
    exact ⟨answers,(Flow.TypedSortQueries.trace_iff (converts family)).mpr steps⟩

end JsProof.Test262.TypedInPlaceSurfaceComposition
