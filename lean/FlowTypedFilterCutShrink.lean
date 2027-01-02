import FlowTypedFilterCutResult
import FlowTypedRegionConversions
import FlowTypedResizeBlock

/-! Allocate the fixed or tracking view and perform the cut for every
byte representation of its initial contents. The fixed view is out
of bounds while the tracking view still exposes its first cell. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedFilterCutComposition
open TypedFilterCut
open TypedArrayStates (Layout targetId bufferId)
open TypedArrayFamily (Factory Features)
open TypedArrayIndex (Snapshot)
open Objects.TypedArrays (Element)
open Objects.DataViews (Bytes)
open Flow.Linear (Code effect require)
open DataViewFlow (Trace)
variable {c : TypedFilterCut.Case} {a b : Snapshot} {e : Element} {le : Bool}
  {f : Factory} {fixed : Bool} {mem : Bytes} {area : TypedFilterCut.Area}
  {p : TypedFilterCut.Program}
open TypedFilterCut.Shrink
open TypedResizeComposition (adjust adjust_iff)
open TypedRegionComposition (construct construct_iff)
open TypedAnswerComposition (Opened opened_iff)
open TypedColumnPlans (writes writes_iff)
open Objects.DataViews (replay Admits Update)
open TypedCtorNewComposition (expect expect_iff)

def Resized (e : Element) (fixed le : Bool) (mem : Bytes) :=
  Trace (adjust bufferId (1*e.bytes) true) (shape.old e mem) true (shape.post e mem) ∧
    (record e fixed 1).length = (if fixed then none else some 1) ∧
    FinishedRun .shrink (snap e fixed le 3 mem) (snap e fixed le 1 (shape.post e mem).data)

theorem resized_iff : Resized e fixed le mem ↔ Ran e fixed le mem := by
  rw [Resized,adjust_iff,finished_iff]
  exact ⟨fun ⟨r,s,g⟩ => ⟨s,r,g⟩,fun old => ⟨old.resize,old.available,old.finished⟩⟩

def view (e : Element) (fixed : Bool) :=
  construct (build e fixed) targetId
    ⟨.done (.ok 0),if fixed then some (.done (.ok 3)) else none⟩

theorem view_iff :
    Trace (view e fixed) 3 (.ok (record e fixed 3)) 3 ↔
      Objects.TypedArrays.Region.Constructed (build e fixed) targetId 3 (.ok (record e fixed 3),3) := by
  apply construct_iff
  exact ⟨fun _ => rfl, by cases fixed; exact True.intro; exact fun _ => rfl⟩

def width (e : Element) : Code Unit Unit :=
  require (TypedArrayFamily.own e .constructor (.named "BYTES_PER_ELEMENT") =
    some (.data (TypedArrayBrands.number e.bytes) false false false)) <|
    expect (e.bytes ≤ 8)

def Configured (e : Element) (fixed le : Bool) :=
  Trace (width e) () () () ∧ Trace (view e fixed) 3 (.ok (record e fixed 3)) 3 ∧
  Opened opening (layout e fixed) (3*e.bytes) ∧
  (∀ i, i < 3 → TypedSearch.KeyProof i ∧ TypedArrayIndex.Valid (record e fixed 3) (.ofNat i) i) ∧
  ∃ log, Trace (writes (record e fixed 3) le 0 TypedFilterCut.Case.shrink.input) []
      TypedFilterCut.Case.shrink.input log ∧
    Admits Update.word log ∧ ∀ pick, Admits pick log → Resized e fixed le (replay pick log)

theorem configured_iff : Configured e fixed le ↔ Prepared e fixed le := by
  rw [Configured,width,TypedArrayFactoryComposition.required,expect_iff,view_iff,opened_iff]
  constructor
  · rintro ⟨w,v,o,k,log,s,ok,rest⟩
    exact ⟨w,v,o,k,log,writes_iff.mp s,ok,fun pick h => resized_iff.mp (rest pick h)⟩
  · rintro ⟨w,v,o,k,log,s,ok,rest⟩
    exact ⟨w,v,o,k,log,writes_iff.mpr s,ok,fun pick h => resized_iff.mpr (rest pick h)⟩

end JsProof.Test262.TypedFilterCutComposition
