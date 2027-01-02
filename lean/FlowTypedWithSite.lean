import FlowTypedWithSeries
import FlowTypedArrayFactoryDetach
import FlowTypedRangeLookup
import FlowTypedViewValidation
import FlowTypedAnswerBatch

/-! Connect the physical source, internal receiver slots and the
prototype method lookup before beginning the call sequence. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedWithComposition
open TypedWith
open TypedArrayIndex (Snapshot)
open Objects.TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features)
open ByteConversions (Column)
open Values (Datum)
open DataViewFlow (Trace)
open Flow.Linear (Code effect ask ask_iff)
open Flow (Runs)
variable {a : Snapshot} {w : Witness} {i k n : Nat} {le : Bool} {v x y : Datum} {ys : Column}
  {s t : Objects.DataViews.History}
open TypedArrayFactoryComposition (detachView release)
open TypedSearch (Data physical)
open TypedRangeComposition (Linked linked_iff)
open TypedCtorNewComposition (acquire)
open TypedAnswerComposition (Input made_iff)
variable {e : Element} {f : Factory} {d : TypedSearch.Data} {host : Bool}
  {p : TypedWith.Program}

def Probed (d : TypedSearch.Data) (e : Element) (f : Factory) (host : Bool) (a : Snapshot) :=
  let q := (d.source.sample e).request
  let l := q.layout e (d.factory f)
  let cap := Objects.TypedArrays.Capacity.live (q.capacity e)
  Trace (Flow.TypedValidation.enter (l.store cap).slots (l.store cap).load TypedArrayStates.target)
    () (.normal a.record) () ∧
    (host = true → Trace (detachView l) cap () .detached ∧
      (TypedSearch.state a true).record = l.record .detached)

theorem probed_iff : Probed d e f host a ↔ TypedSearch.Slot d e f host a := by
  unfold Probed TypedSearch.Slot
  dsimp only
  exact and_congr Flow.TypedValidation.enter_iff ⟨fun h yes => ⟨(release.mp (h yes).1).1,(h yes).2⟩,
    fun h yes => ⟨release.mpr ⟨(h yes).1,rfl⟩,(h yes).2⟩⟩

def Run (p : TypedWith.Program) (le : Bool) (f : Factory) (e : Element) :=
  let d := p.source
  let req := (d.source.sample e).request
  Linked "with" method (req.layout e (d.factory f)) (.live (req.capacity e)) ∧
  ∃ mem, Input d.source e (d.factory f) le mem ∧
    Probed d e f false (physical d e f le mem) ∧
    TypedStorage.Image (physical d e f le mem) p.cells ∧
    Sequence (physical d e f le mem) p.mode TypedWith.start p.calls

theorem run_iff : (Trace (acquire e p.source.source) () () () ∧ Run p le f e) ↔
    Invoked p e f le := by
  constructor
  · rintro ⟨seen,link,mem,init,valid,image,steps⟩
    exact ⟨linked_iff.mp link,mem,made_iff.mp ⟨seen,init⟩,probed_iff.mp valid,
      TypedStorage.image_iff.mp image,sequence_iff.mp steps⟩
  · rintro ⟨link,mem,made,valid,image,steps⟩
    obtain ⟨seen,init⟩ := made_iff.mpr made
    exact ⟨seen,linked_iff.mpr link,mem,init,probed_iff.mpr valid,
      TypedStorage.image_iff.mpr image,sequence_iff.mpr steps⟩

end JsProof.Test262.TypedWithComposition
