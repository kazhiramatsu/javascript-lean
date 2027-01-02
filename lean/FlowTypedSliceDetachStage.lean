import FlowTypedSliceDetachSpecies

/-! The selected hook determines which concrete receiver owns the
buffer passed to the host. The selected ID, arguments and final log
are verified against both the setup and the constructor execution. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSliceDetachComposition
open TypedSliceDetach
open TypedSpecies (initial resultId sourceBuffer outputBuffer)
open Objects.TypedArrays (Element Witness Capacity)
open Objects.TypedArrays.Window (Span Transfer)
open Objects.TypedArrays.Species (Arguments)
open TypedArrayFamily (Factory Family Features)
open Flow.Linear (Code machine effect)
open DataViewFlow (Trace)
open GeneratorMeta (V)
variable {a b : Task} {e : Element} {f : Factory} {h t : History}
open TypedWindowComposition (find Inherited find_iff issue_iff)
open TypedArrayFactoryComposition (detachView release)

def Owner (a : Task) (e : Element) (f : Factory) :=
  let q := if a.hook = .result then a.target else a.run.source
  let k := if a.hook = .result then a.hook.kind e else e
  let n := if a.hook = .result then a.target.capacity (a.hook.kind e)
    else a.run.source.capacity e
  Trace (detachView (q.layout k f)) (.live n) () .detached

def Setup (a : Task) (e : Element) (f : Factory) :=
  Allocated a.run.source e f ∧ Allocated a.target (a.hook.kind e) f ∧
    Inherited (a.run.source.layout e f) .slice ∧ Prepared a (realm a) ∧
    Trace (TypedWindowComposition.issue .absent (sample a e f) a.run.request)
      TypedWindow.initial (.normal a.run.span) TypedWindow.initial ∧
    Selected a ∧ Construct a e ∧ Owner a e f ∧
    (finalHeap a e).extra = ⟨a.run.before+1,some a.hook.owner,events a e⟩

theorem setup_iff :
    (Trace (find e .slice) () () () ∧ Setup a e f) ↔ Executed a e f := by
  constructor
  · rintro ⟨found,src,dst,link,edits,cast,selected,ctor,owner,log⟩
    exact ⟨allocated_iff.mp src,allocated_iff.mp dst,find_iff.mp ⟨found,link⟩,
      prepared_iff.mp edits,issue_iff.mp cast,selected_iff.mp selected,
      construct_iff.mp ctor,(TypedArrayFactoryComposition.release.mp owner).1,log⟩
  · intro ok
    obtain ⟨found,link⟩ := find_iff.mpr ok.found
    exact ⟨found,allocated_iff.mpr ok.source,allocated_iff.mpr ok.dest,link,
      prepared_iff.mpr ok.setup,issue_iff.mpr ok.prepare,selected_iff.mpr ok.selectedCtor,
      (construct_iff (f:=f)).mpr ok.construct,TypedArrayFactoryComposition.release.mpr ⟨ok.detached,rfl⟩,ok.effect⟩

def Failure (a : Task) (e : Element) (f : Factory) (n : Nat) :=
  Setup a e f ∧ (entry a).extra.counter = 0+1 ∧ (finalHeap a e).extra.counter = n ∧
    Response a e f .typeError ∧
    (a.hook = .result → Allocates a e f .typeError ∧ validation a e f = .typeError) ∧
    (a.hook ≠ .result → Allocates a e f (.normal (result a e f)) ∧
      validation a e f = .normal (result a e f))

theorem failure_iff {n : Nat} :
    (Trace (find e .slice) () () () ∧ Failure a e f n) ↔ Raised a e f n := by
  constructor
  · rintro ⟨get,init,caller,count,failed,dst,src⟩
    refine ⟨setup_iff.mp ⟨get,init⟩,caller,count,response_iff.mp failed,?_,?_⟩
    · exact fun yes => ⟨allocates_iff.mp (dst yes).1,(dst yes).2⟩
    · exact fun no => ⟨allocates_iff.mp (src no).1,(src no).2,fun bad =>
        distinct_failures (src no).1 (allocates_iff.mpr bad)⟩
  · intro ok
    obtain ⟨get,init⟩ := setup_iff.mpr ok.ran
    exact ⟨get,init,ok.caller,ok.countOK,response_iff.mpr ok.error,
      fun yes => ⟨allocates_iff.mpr (ok.destination yes).1,(ok.destination yes).2⟩,
      fun no => ⟨allocates_iff.mpr (ok.source no).1,(ok.source no).2.1⟩⟩

end JsProof.Test262.TypedSliceDetachComposition
