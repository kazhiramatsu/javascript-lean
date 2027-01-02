import FlowTypedNaNMap
import FlowTypedWindowNative
import FlowTypedColumnWrites
import Test262TypedNaNOrigin

/-! The second construction uses the same literal slots as the first.
The map branch selects the species result and passes the callback's
actual write history to the element conversion loop. -/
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
  {log : Objects.DataViews.History} {a b : Witness} {s t : Bytes} {n i : Nat}
open TypedNaNOrigin (Second)
open TypedNaNCopy (source species afterGetter)
open TypedSpeciesDefault (fresh)
open TypedStaticStore (layout)
open TypedWindowComposition (Inherited inherited_iff)
open TypedSpeciesComposition (allocate allocate_iff)
open TypedSearchComposition (source_iff)
open TypedColumnPlans (writes writes_iff)
open TypedArrayFactoryComposition (build build_iff)
variable {p : TypedNaNOrigin.Program}

def Another (e : Element) (le : Bool) (log : Objects.DataViews.History) : TypedNaNOrigin.Program → Prop
  | .twice =>
    Trace (TypedSearchComposition.source (.list (column count))) () () () ∧
    (∃ w, Trace (build (.direct count) e .passthrough) () w ()) ∧
    Trace (writes (fresh e count) le 0 (column count)) [] (column count) log
  | .mapped i =>
    i = TypedNaNOrigin.start.extra.pos ∧ Inherited (layout count e .passthrough) (.map nan) ∧
    Trace (allocate 2 (.size count) (fresh e count) id (source e))
      TypedSpecies.initial (.normal (fresh e count)) afterGetter ∧ MappedRun ∧
    Trace (writes (fresh e count) le 0 TypedNaNOrigin.complete.heap.extra.writes.reverse)
      [] (column count) log

theorem another_iff : Another e le log p ↔ Second e le log p := by
  cases p with
  | twice =>
    constructor
    · rintro ⟨array,⟨_,setup⟩,written⟩
      exact .direct ((source_iff (e:=e)).mp array) (build_iff.mp setup).1 (writes_iff.mp written)
    · intro done
      cases done with
      | direct arr setup made =>
        exact ⟨(source_iff (e:=e)).mpr arr,⟨_,build_iff.mpr ⟨setup,rfl⟩⟩,writes_iff.mpr made⟩
  | mapped i =>
    constructor
    · rintro ⟨eq,lookup,new,mapped,run⟩
      exact .viaMap eq (inherited_iff.mp lookup) (allocate_iff.mp (Flow.VM.execution_iff.mp new))
        (mapped_iff.mp mapped) (writes_iff.mp run)
    · intro done
      cases done with
      | viaMap eq lookup new mapped run =>
        exact ⟨eq,inherited_iff.mpr lookup,Flow.VM.execution_iff.mpr (allocate_iff.mpr new),
          mapped_iff.mpr mapped,writes_iff.mpr run⟩

end JsProof.Test262.NaNFlow
