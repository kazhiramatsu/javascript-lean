import FlowResizeCopyHook
import FlowTypedRangeEdition

/-! Compare the complete result of each edition at the same reachable
resize. The two byte walks disagree on the final element of the view. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeCopy
open IteratorResize (Buffer Region span extent)
open Objects.TypedArrays (Witness Element)
open Objects.TypedArrays.Window (Span)
open Objects.DataViews (Bytes zeros)
open Objects.Resizable (Block)
open Flow.Linear (Code machine effect require require_iff isolate)
open Flow (Runs)
open DataViewFlow (Trace)
open TypedRABCopy (Scenario Action Call tracking updated written moved values layout result)
open IteratorSearch (start)
open IteratorStable (empty)
open TypedResizeComposition (snapshot snapshot_iff)
open Objects.ArrayRange (Copy)
open Values (Datum)
variable {e : Element} {le : Bool} {r : Scenario} {s u y : Buffer}
  {b t z : Block} {q : Call} {c : Copy} {p : Option Copy} {a : Action}
  {want : List Datum} {xs ys : List Action}
open TypedRABCopy (overlap shorter old clipped oldResult newResult)
open ForOf.Resize (observed load)
open Flow.TypedRanges (Moves walk25 walk26 walk25_iff walk26_iff)
open Flow.Linear (fetch)

def scalar (e : Element) (le : Bool) (i : Nat) : Code Block Values.Number :=
  .read fun b => fetch (observed (load e le i b)) .done

theorem scalar_iff {n i : Nat} : Trace (scalar e le i) b (.ofNat n) b ↔
    observed (load e le i b) = some (.ofNat n) := by
  rw [Trace,Flow.VM.execution_iff,scalar,Runs.read_iff,Flow.Linear.fetch_runs]
  constructor
  · rintro ⟨_,seen,h⟩; cases h; exact seen
  · exact fun h => ⟨_,h,.done⟩

structure Observation (s : Buffer) (e : Element) (le : Bool) (b : Block)
    (want : List Datum) : Prop where
  image : Trace (snapshot e le s b) () () ()
  length : (tracking.record e b).length = some s.size
  data : ∀ i, i < s.size → Trace (scalar e le i) b (.ofNat (s.cell i)) b
  same : values s = want

theorem observation_iff :
    Observation s e le b want ↔ TypedRABCopy.Observation s e le b want :=
  ⟨fun h => ⟨snapshot_iff.mp h.image,h.length,fun i hi => scalar_iff.mp (h.data i hi),h.same⟩,
   fun h => ⟨snapshot_iff.mpr h.image,h.length,fun i hi => scalar_iff.mpr (h.data i hi),h.same⟩⟩

theorem contrast (e : Element) (le : Bool) :
    Checked shorter (updated (empty 4)) ⟨.target,1,none⟩ (some overlap) ∧
    ∃ b t, ResizeAccess.Fill e le .linear 0 4 (empty 4) (extent e 4 zeros) b ∧
      Hook shorter (updated (empty 4)) e le b t ∧
      Moves (walk25 (tracking.view e) overlap 3) t.data (old e t).data ∧
      Moves (walk26 (tracking.view e) overlap 3) t.data (written e t overlap 3).data ∧
      Observation clipped e le (old e t) oldResult ∧
      Observation (moved clipped overlap) e le (written e t overlap 3) newResult ∧
      ¬ Observation clipped e le (old e t) newResult ∧
      load e le 2 (old e t) ≠ load e le 2 (written e t overlap 3) := by
  obtain ⟨b,t,seed,hook,sep⟩ := TypedRABCopy.reachable e le
  exact ⟨checked_iff.mpr (TypedRABCopy.classified TypedRABCopy.overlap_plan),b,t,
    ResizeAccess.fill_iff.mpr seed,hook_iff.mpr hook,walk25_iff.mpr rfl,walk26_iff.mpr rfl,
    observation_iff.mpr sep.previous,observation_iff.mpr sep.recent,
    fun bad => sep.prevented (observation_iff.mp bad),sep.differs⟩

end JsProof.Test262.ResizeCopy
