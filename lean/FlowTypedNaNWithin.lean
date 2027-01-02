import FlowTypedNaNReads
import FlowTypedColumnWrites
import FlowTypedRangeMove
import FlowTypedRangeLookup
import FlowTypedRangeHooks
import Test262TypedNaNCopyWithin

/-! In-place doubling has a single live buffer. The two byte views
are compared after the copy, including on length-tracking views. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.NaNFlow
open Flow.Linear (Code machine)
open DataViewFlow (Trace)
open Values (Datum Number)
open Objects.DataViews (Encoding History Admits replay Bytes)
open Objects.TypedArrays (Witness Element)
open TypedArrayFamily (Factory Features floats)
open TypedNaNCopy (column count nan)
variable {e : Element} {f : Factory} {le half : Bool}
  {log : History} {a b : Witness} {s t : Bytes} {n i : Nat}
open TypedNaNCopy (total left right ready afterCopy Within)
open TypedStaticStore (layout record)
open TypedArrayFactoryComposition (build build_iff)
open TypedColumnPlans (writes writes_iff)
open TypedRangeComposition (normal normal_iff Linked linked_iff)
open Flow.TypedRanges (Moves copy copied)
open TypedArrayIndex (Valid)
open GeneratorMeta (num)

def requested :=
  Trace (normal .numeric (some total) (.copyWithin (num count) (num 0) .undef))
    TypedRange.start (.normal (.copyWithin TypedNaNCopy.split total)) TypedRange.start

theorem requested_iff : requested ↔ ready := normal_iff

def doubling (e : Element) (f : Factory) :=
  copy (record total e f).view TypedNaNCopy.split total

def Duplicated (e : Element) (f : Factory) (s : Bytes) :=
  ∃ t, Trace (doubling e f) s () t ∧
    Compared (left (count*e.bytes)) (right (count*e.bytes) f) (count*e.bytes) t

theorem duplicated_iff :
    Duplicated e f s ↔ TypedNaNCopy.Equal (left (count*e.bytes)) (right (count*e.bytes) f)
      (count*e.bytes) (afterCopy e f s) := by
  constructor
  · rintro ⟨t,run,seen⟩
    have eq : afterCopy e f s = t := copied.mp run
    cases eq
    exact compared_iff.mp seen
  · exact fun ok => ⟨_,copied.mpr rfl,compared_iff.mpr ok⟩

structure Doubling (e : Element) (f : Factory) (le : Bool) : Prop where
  built : Trace (build (.via total) e f) () (record total e f) ()
  length : (record total e f).length = some total
  capacity : (record total e f).capacity = .live (count*e.bytes + count*e.bytes)
  method : ∀ cap, Linked "copyWithin" TypedRange.method (layout total e f) cap
  writes : ∃ log, Trace (writes (record total e f) le 0 (column count)) [] (column count) log ∧
    (∀ i, i < count → Valid (record total e f) (.ofNat i) i) ∧ requested ∧
    ∀ pick : Encoding, Admits pick log →
      Trace (nanCells (record total e f) le) (replay pick log) () (replay pick log) ∧
      Duplicated e f (replay pick log)

theorem doubling_iff : Doubling e f le ↔ Within e f le := by
  constructor
  · intro ok
    obtain ⟨log,run,valid,call,reads⟩ := ok.writes
    have written := writes_iff.mp run
    refine ⟨(build_iff.mp ok.built).1,ok.length,ok.capacity,fun cap => linked_iff.mp (ok.method cap),
      log,written,⟨_,written.admits⟩,fun pick legal => ?_⟩
    obtain ⟨values,duped⟩ := reads pick legal
    exact ⟨fun i h => ⟨valid i h,nanCells_iff.mp values i h⟩,
      requested_iff.mp call,duplicated_iff.mp duped⟩
  · intro ok
    obtain ⟨log,written,⟨choice,allowed⟩,all⟩ := ok.writes
    have first := all choice allowed
    refine ⟨build_iff.mpr ⟨ok.built,rfl⟩,ok.length,ok.capacity,fun cap => linked_iff.mpr (ok.method cap),
      log,writes_iff.mpr written,fun i h => (first.1 i h).1,
      requested_iff.mpr first.2.1,fun pick legal => ?_⟩
    have result := all pick legal
    exact ⟨nanCells_iff.mpr fun i h => (result.1 i h).2,duplicated_iff.mpr result.2.2⟩

end JsProof.Test262.NaNFlow
