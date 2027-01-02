import FlowResizeProbeChecked
import FlowResizeLengthCreate
import Test262TypedRABProbeSingle

/-! The fromIndex callback reduces the actual byte size to zero.
Record every absent post-conversion index while retaining the initial
search bound and both length getter results. -/
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.Test262.ResizeProbe.Single
open TypedArrayBrands (number)
open IteratorResize (owner)
open IteratorSearch (argument update)
open Objects.TypedArrays (Element)
open TypedResizeComposition (adjust adjust_iff)
open ResizeStable (validate validate_iff)
open TypedStorage (Returned returned_iff)
open DataViewFlow (Trace)
variable {p : TypedRABProbe.Single.Program} {e : Element} {le : Bool}

def Invoked (p : TypedRABProbe.Single.Program) (e : Element) (le : Bool) :=
  Observed p.region e (p.block e) (p.backing e) (p.input e le) (offset p.edit)
    IteratorSearch.start (.normal (.primitive (.flag p.answer))) (update IteratorSearch.start)

theorem invoked_iff : Invoked p e le ↔
    TypedRABProbe.dispatch .includes p.region e (p.block e) ∧
    Objects.TypedArrays.Search.Invoked (p.backing e) (p.input e le) IteratorSearch.start
      (.normal (.primitive (.flag p.answer)),update IteratorSearch.start) :=
  observed_iff (p:=p.input e le) (offset_eq p.edit IteratorSearch.start)

def Made (p : TypedRABProbe.Single.Program) (e : Element) :=
  Trace (ResizeLength.build ⟨p.offset*e.bytes,none⟩ e (p.size*e.bytes) false 0 owner)
    () (.ok (p.region.record e (p.block e))) ()

theorem made_iff : Made p e ↔ Objects.TypedArrays.Region.Constructed (p.make e) owner ()
    (.ok (p.region.record e (p.block e)),()) :=
  ResizeLength.build_iff (s:=⟨p.offset*e.bytes,none⟩) (e:=e) (n:=p.size*e.bytes) (fixed:=false) (id:=0)

structure Complete (p : TypedRABProbe.Single.Program) (le : Bool) (e : Element) : Prop where
  capacity : p.size*e.bytes ≤ p.maximum*e.bytes
  built : Made p e
  before : Returned (p.layout e) (.live (p.block e).size) .length (number p.count)
  accepted : Trace (validate (p.region.record e (p.block e))) ()
    (.normal (p.region.record e (p.block e))) ()
  captured : (p.region.record e (p.block e)).length = some p.count
  converted : Trace (ResizeAt.primitive p.edit (.object argument)) IteratorSearch.start
    (.normal (.primitive (.number p.position))) (update IteratorSearch.start)
  shrunk : Trace (adjust 0 0 true) (p.block e) true (p.current e (update IteratorSearch.start))
  invisible : ∀ k, let b := p.current e (update IteratorSearch.start)
    Trace (ResizeStable.slot p.region e le k) b none b
  result : Invoked p e le
  after : Returned (p.layout e) (.live (p.current e (update IteratorSearch.start)).size)
    .length (number p.final)

theorem complete_iff : Complete p le e ↔ TypedRABProbe.Single.Complete p le e := by
  constructor
  · intro h
    obtain ⟨lookup,result⟩ := invoked_iff.mp h.result
    exact ⟨h.capacity,made_iff.mp h.built,returned_iff.mp h.before,lookup,
      validate_iff.mp h.accepted,h.captured,ResizeAt.primitive_iff.mp h.converted,
      adjust_iff.mp h.shrunk,fun k => ResizeStable.slot_iff.mp (h.invisible k),
      result,returned_iff.mp h.after⟩
  · intro h
    exact ⟨h.capacity,made_iff.mpr h.built,returned_iff.mpr h.before,
      validate_iff.mpr h.accepted,h.captured,ResizeAt.primitive_iff.mpr h.converted,
      adjust_iff.mpr h.shrunk,fun k => ResizeStable.slot_iff.mpr (h.invisible k),
      invoked_iff.mpr ⟨h.lookup,h.result⟩,returned_iff.mpr h.after⟩

end JsProof.Test262.ResizeProbe.Single
