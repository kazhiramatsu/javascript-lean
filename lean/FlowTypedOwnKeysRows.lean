import FlowTypedOwnKeysSource

/-! Preserve row order for each factory invocation. The constructor
trace is common to both endian variants, while their element stores
and the resulting indexed observations remain separate. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedOwnKeysComposition
open TypedOwnKeys
open Objects.TypedArrays (Witness Element)
open TypedArrayFamily (Factory Family)
open DataViewFlow (Trace)
open Flow.Linear (Code machine)
variable {w : Witness} {e : Element} {f : Factory} {s : Style}
  {family : Family} {le : Bool} {p : TypedOwnKeys.Program}
open TypedSpecies (Input)
open TypedArrayFactoryComposition (actual build build_iff)
open TypedSetStoreComposition (assertResult assert_iff)
open TypedRangeComposition (sequence_iff)
variable {src : Source} {r : Row}

def beginView (family : Family) (e : Element) (f : Factory) : Source → Code Unit Unit
  | .empty => (Flow.Linear.isolate TypedArrayInstances.initial (allocate e)).bind fun _ => .done ()
  | .factory xs _ =>
    let q := (Input.mk family xs).sample.request
    assertResult (build q e f) (actual q e f)

theorem started (run : Produced family e f le src w) :
    Trace (beginView family e f src) () () () := by
  cases run with
  | empty ok =>
    rw [beginView,Trace,Flow.VM.execution_iff,Flow.Runs.bind_iff]
    exact ⟨(_, _),_,Flow.Linear.isolate_iff.mpr ⟨Flow.VM.execution_iff.mp ok,rfl⟩,.done⟩
  | direct prep | region prep _ _ =>
    exact assert_iff.mpr (build_iff.mpr ⟨(TypedFill.initialized_iff.mp prep).allocated,rfl⟩)

def RowRead (p : TypedOwnKeys.Program) (e : Element) (f : Factory) (le : Bool) (r : Row) :=
  ∃ w, Produced p.family e f le r.source w ∧ Enumeration w p.style r.expected

theorem row_iff : RowRead p e f le r ↔ Observed p e f le r :=
  ⟨fun ⟨w,make,result⟩ => ⟨w,produced_iff.mp make,enumeration_iff.mp result⟩,
    fun ⟨w,make,result⟩ => ⟨w,produced_iff.mpr make,enumeration_iff.mpr result⟩⟩

def rows (p : TypedOwnKeys.Program) (e : Element) (f : Factory) :=
  Flow.Series.compile (fun r : Row => beginView p.family e f r.source) p.rows

def Tests (p : TypedOwnKeys.Program) (e : Element) (f : Factory) :=
  ∀ le, ∀ r ∈ p.rows, RowRead p e f le r

theorem rows_iff :
    (Trace (rows p e f) () () () ∧ Tests p e f) ↔
      ∀ le, TypedRange.Sequence (Observed p e f le) p.rows := by
  rw [rows,TypedArrayVisits.each]
  constructor
  · exact fun hit le => sequence_iff.mpr fun r h => row_iff.mp (hit.2 le r h)
  · intro hit
    have all : Tests p e f :=
      fun le _ h => row_iff.mpr (sequence_iff.mp (hit le) _ h)
    refine ⟨fun r h => ?_,all⟩
    obtain ⟨_,q,_⟩ := all false r h
    exact started q

end JsProof.Test262.TypedOwnKeysComposition
