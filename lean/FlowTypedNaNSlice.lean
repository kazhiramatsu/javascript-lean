import FlowTypedNaNClone
import FlowTypedNaNLoad
import FlowTypedWindowRefresh

/-! Slice validates its receiver, runs the default species getter,
and copies each possible realization of the input, including noncanonical
NaN payloads. A legal encoding always exists for a completed load. -/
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
open TypedNaNCopy (source loaded span species afterGetter stock Slice)
open TypedSpeciesDefault (fresh)
open TypedStaticStore (layout)
open TypedWindowComposition (Inherited inherited_iff issue issue_iff)
open TypedSpeciesComposition (fire dispatches returning returning_ok)

def invoke (e : Element) :=
  Flow.TypedWindows.invoke (species e) fire (returning 2 (.size count) (fresh e count) id)
    (source e) span

theorem invoked {out : Objects.Completion Objects.TypedArrays.Window.Transfer} :
    Trace (invoke e) TypedSpecies.initial out afterGetter ↔
      Objects.TypedArrays.Window.Invoked (species e) (source e) span
        TypedSpecies.initial (out,afterGetter) :=
  Flow.TypedWindows.invoked dispatches (returning_ok 2 (.size count) (fresh e count) id)

structure Slicing (e : Element) (le : Bool) : Prop where
  full : (stock e).length = some count
  method : Inherited (layout count e .passthrough) .slice
  bounds : Trace (issue .absent (source e) ⟨.slice,.undef,.undef⟩)
    TypedWindow.initial (.normal span) TypedWindow.initial
  allocation : Trace (invoke e) TypedSpecies.initial
    (.normal (.copy (fresh e count) (source e) 0 count)) afterGetter
  run : ∃ log, Stock e le log ∧ ∀ pick : Encoding, Admits pick log →
    Trace (nanCells (source e) le) (loaded (replay pick log)) () (loaded (replay pick log)) ∧
      ∃ t, Cloned e (replay pick log) t

theorem slicing_iff : Slicing e le ↔ Slice e le := by
  constructor
  · intro ok
    obtain ⟨log,load,all⟩ := ok.run
    refine ⟨ok.full,inherited_iff.mp ok.method,issue_iff.mp ok.bounds,invoked.mp ok.allocation,
      log,load_iff.mp load,⟨_,valid load⟩,fun pick legal => ?_⟩
    obtain ⟨reads,t,run⟩ := all pick legal
    exact ⟨nanCells_iff.mp reads,t,cloned_iff.mp run⟩
  · intro ok
    obtain ⟨log,load,_,all⟩ := ok.run
    refine ⟨ok.full,inherited_iff.mpr ok.method,issue_iff.mpr ok.bounds,invoked.mpr ok.allocation,
      log,load_iff.mpr load,fun pick legal => ?_⟩
    obtain ⟨reads,t,run⟩ := all pick legal
    exact ⟨nanCells_iff.mpr reads,t,cloned_iff.mpr run⟩

end JsProof.Test262.NaNFlow
