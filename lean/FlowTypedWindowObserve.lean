import FlowTypedWindowNative
import FlowTypedStorageIndexed

/-! All indexed reads see the post-operation storage. The source
remains stable even when the returned view shares its backing bytes. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedWindowComposition
open TypedWindow
open Objects.TypedArrays (Element Witness Capacity)
open Objects.TypedArrays.Window (Method Request Span)
open TypedArrayFamily (Family Factory Features)
open TypedSpecies (Input original)
open Objects.DataViews (Bytes)
open Flow.Linear (Code effect machine)
open DataViewFlow (Trace)
open GeneratorMeta (V num)
variable {e : Element} {f : Factory} {w : Witness} {q : Request} {m : Method}
  {a : Input} {env : Setup} {cut : Span} {h t : Memory} {le : Bool} {mem : Bytes}
open TypedCtorNewComposition (expect expect_iff)
open TypedStorage (Indexed indexed_iff)
open TypedSpecies (sourceBuffer)
open TypedArrayStates (bufferId)
variable {r : Row}

def Phases (a : Input) (env : Setup) (e : Element) (f : Factory) (le : Bool)
    (mem : Bytes) (r : Row) (cut : Span) (t : Memory) :=
  let w := original a e f
  let m := r.request.method
  let dst := output w cut m
  let data := post w cut (rebase mem) m
  Inherited (a.sample.request.layout e f) (op m) ∧
    Trace (issue env w r.request) initial (.normal cut) t ∧
    Objects.TypedArrays.Window.Bound cut a.cells.length ∧ Created w cut m ∧
    Moved w cut a.cells.length (rebase mem) m ∧
    (∀ i, data sourceBuffer i = mem bufferId i) ∧
    Trace (expect (dst.length = some r.expected.length)) () () () ∧
    Indexed dst le data r.expected

def select (e : Element) (r : Row) := find e (op r.request.method)

theorem phases_iff :
    (Trace (select e r) () () () ∧ Phases a env e f le mem r cut t) ↔
      Observed a e f le mem env r cut t := by
  constructor
  · rintro ⟨get,inherited,ran,bounds,created,moved,unchanged,size,read⟩
    exact ⟨find_iff.mp ⟨get,inherited⟩,issue_iff.mp ran,bounds,created_iff.mp created,
      moved_iff.mp moved,unchanged,expect_iff.mp size,indexed_iff.mp read⟩
  · intro hit
    obtain ⟨get,inherited⟩ := find_iff.mpr hit.get
    exact ⟨get,inherited,issue_iff.mpr hit.cast,hit.bounds,created_iff.mpr hit.species,
      moved_iff.mpr hit.transfer,hit.stable,expect_iff.mpr hit.size,indexed_iff.mpr hit.getIndex⟩

def Completed (a : Input) (env : Setup) (e : Element) (f : Factory) (le : Bool)
    (mem : Bytes) (r : Row) := ∃ cut t, Phases a env e f le mem r cut t

theorem completed_iff :
    (Trace (select e r) () () () ∧ Completed a env e f le mem r) ↔
      Successful a env e f le mem r := by
  constructor
  · rintro ⟨get,cut,t,checks⟩
    exact ⟨cut,t,phases_iff.mp ⟨get,checks⟩⟩
  · rintro ⟨cut,t,done⟩
    obtain ⟨get,checks⟩ := phases_iff.mpr done
    exact ⟨get,cut,t,checks⟩

end JsProof.Test262.TypedWindowComposition
