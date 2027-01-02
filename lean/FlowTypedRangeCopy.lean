import FlowTypedRangeSeries
import FlowTypedRangeSafe
import FlowTypedSetTablesEntry
import FlowTypedStorageIndexed

/-! Keep the byte store that really results from the requested range.
The interval bounds derived from normal conversion prove that either
edition of copyWithin produces those exact bytes on a stable receiver. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRangeComposition
open TypedRange
open Objects (Heap)
open Objects.TypedArrays (Element Witness Capacity)
open Objects.TypedArrays.Ranges (Ops Request)
open TypedArrayFamily (Family Factory Features)
open TypedSetGate (isBig)
open Flow.Linear (Code effect sequence fetch require)
open Flow.TypedRanges (Port Models Command prepare prepare_iff)
open GeneratorMeta (V str)
open Values (Datum)
open DataViewFlow (Trace)
open TypedSetTables (view)
open TypedSetGate (layout)
open TypedSetTablesComposition (Created created_iff)
open TypedCtorNewComposition (expect expect_iff)
open Objects.ArrayRange (Copy)
open Objects.DataViews (Bytes)
open Objects.TypedArrays (Witness)
open ByteConversions (Column)
open TypedSetCopyComposition (contents_iff)
open Flow.TypedRanges (Moves copied placed walk25 walk26 both_editions)
open Objects.TypedArrays.Ranges (copy)
variable {w : Witness} {le : Bool} {h t : Bytes} {c : Copy} {xs ys : Column}
  {r : Row} {k : Family} {e : Element} {f : Factory} {last : Memory}

def Compared (w : Witness) (xs ys : Column) (c : Copy) (le : Bool) (h t : Bytes) :=
  Trace (TypedSetCopyComposition.read w le h 0 xs) () () () ∧
  Moves (Flow.TypedRanges.copy w.view c xs.length) h t ∧
  Moves (walk25 w.view c xs.length) h t ∧ Moves (walk26 w.view c xs.length) h t ∧
  Trace (expect (w.length = some ys.length)) () () () ∧ TypedStorage.Indexed w le t ys

theorem observed (check : Compared w xs ys c le h t) :
    copy w.view c xs.length h = t ∧ Observation w xs ys c le h t :=
  ⟨copied.mp check.2.1,contents_iff.mp check.1,placed check.2.1,expect_iff.mp check.2.2.2.2.1,
    TypedStorage.indexed_iff.mp check.2.2.2.2.2⟩

theorem compared (len : w.length = some r.input.length)
    (valid : Trace (normal k w.length r.request) start (.normal (.copyWithin c r.input.length)) last)
    (input : Observation w r.input r.expected c le h (copy w.view c r.input.length h)) :
    Compared w r.input r.expected c le h (copy w.view c r.input.length h) := by
  obtain ⟨earlier,later⟩ := both_editions
    (models dispatches (fun _ => w.length) callable (isBig k)) len valid w.view h
  exact ⟨contents_iff.mpr input.initial,copied.mpr rfl,earlier,later,
    expect_iff.mpr input.sameLength,TypedStorage.indexed_iff.mpr input.reads⟩

def Trial (k : Family) (e : Element) (f : Factory) (r : Row) :=
  let w := view .factory r.input e f
  Linked "copyWithin" method (layout r.input e f) w.capacity ∧
  ∀ le, ∃ h c last t,
    Created .factory r.input e f le h ∧
    Trace (normal k w.length r.request) start (.normal (.copyWithin c r.input.length)) last ∧
    Compared w r.input r.expected c le h t

theorem trial_iff :
    (Trace (member "copyWithin" method e) () () () ∧ Trial k e f r) ↔ Successful r k e f := by
  constructor
  · rintro ⟨_,method,all⟩
    refine ⟨linked_iff.mp method,?_⟩
    intro le
    obtain ⟨h,c,last,t,init,ok,read⟩ := all le
    obtain ⟨rfl,post⟩ := observed read
    exact ⟨h,c,last,created_iff.mp init,normal_iff.mp ok,post⟩
  · rintro ⟨method,all⟩
    obtain ⟨ran,link⟩ := member_iff.mpr method
    refine ⟨ran,link,?_⟩
    intro le
    obtain ⟨h,c,last,init,ok,post⟩ := all le
    exact ⟨h,c,last,_,created_iff.mpr init,normal_iff.mpr ok,
      compared init.size (normal_iff.mpr ok) post⟩

end JsProof.Test262.TypedRangeComposition
