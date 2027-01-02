import FlowTypedFilterCutResult
import FlowTypedArrayFactoryDetach
import FlowTypedStorageGetter
import FlowTypedTransferDirect

/-! Detachment occurs on the view that supplied the first read, with
the capacity and buffer identity returned by the actual receiver. -/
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
open TypedAnswerComposition (Opened opened_iff made_iff)
open TypedCtorNewComposition (acquire)
open TypedArrayFactoryComposition (detachView release)

def DetachedRun (c : TypedFilterCut.Case) (e : Element) (f : Factory) (le : Bool) :=
  let s := c.seed.sample e
  let q := s.request
  let l := q.layout e f
  ∃ mem, TypedAnswerComposition.Input c.seed e f le mem ∧
    Opened opening l (q.capacity e) ∧
    TypedStorage.Returned l (.live (q.capacity e)) .buffer (.object bufferId) ∧
    Trace (detachView l) (.live (q.capacity e)) () .detached ∧
    FinishedRun c (s.snapshot e f le mem) (off (s.snapshot e f le mem))

theorem detached_iff :
    (Trace (acquire e c.seed) () () () ∧ DetachedRun c e f le) ↔ Detached c e f le := by
  constructor
  · rintro ⟨seen,mem,init,ready,backing,releaseStep,out⟩
    exact ⟨mem,made_iff.mp ⟨seen,init⟩,opened_iff.mp ready,TypedStorage.returned_iff.mp backing,
      (release.mp releaseStep).1,finished_iff.mp out⟩
  · rintro ⟨mem,made,ready,backing,detached,out⟩
    obtain ⟨seen,init⟩ := made_iff.mpr made
    exact ⟨seen,mem,init,opened_iff.mpr ready,TypedStorage.returned_iff.mpr backing,
      release.mpr ⟨detached,rfl⟩,finished_iff.mpr out⟩

def DetachedVisits (p : TypedFilterCut.Program) (flags : Features) (half le : Bool) :=
  TypedTransferPlans.Direct (fun _ k => acquire k p.c.seed)
    (fun factory k => p.result.output k = p.c.expected k ∧ DetachedRun p.c k factory le)
    (p.c.family.elements half) (TypedArraySetup.factories .mutable flags)

theorem detachedVisits_iff {flags : Features} {half : Bool} :
    DetachedVisits p flags half le ↔
      TypedSpan.Every (fun factory => TypedArrayFamily.Visits
        (fun k => p.result.output k = p.c.expected k ∧ Detached p.c k factory le)
        (p.c.family.elements half)) (TypedArraySetup.factories .mutable flags) := by
  rw [DetachedVisits,TypedAnswerComposition.each_iff]
  apply TypedTransferPlans.direct_iff
  intro factory k
  exact ⟨fun ⟨seen,eq,other⟩ => ⟨eq,detached_iff.mp ⟨seen,other⟩⟩,
    fun ⟨eq,run⟩ => ⟨(detached_iff.mpr run).1,eq,(detached_iff.mpr run).2⟩⟩

end JsProof.Test262.TypedFilterCutComposition
