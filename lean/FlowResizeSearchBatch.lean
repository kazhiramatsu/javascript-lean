import FlowResizeSearchBytes
import FlowTypedArrayVisitsChecks

/-! Initialize a fresh buffer for every case and every constructor
visit. The paired search command reuses the first search state. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeSearch
open IteratorResizeCallback (Memory State)
open IteratorResize (Image owner extent)
open IteratorSearch (Case Ready entry start update Searched)
open Flow.Linear (Code machine effect require require_iff isolate)
open Flow (Runs)
open Objects.TypedArrays (Element)
open Objects.Resizable (Block)
open Objects.ArraySearch (Trail Visits answer)
open Objects.Assign (lengthKey)
open TypedArrayResize (format)
open DataViewFlow (Trace)
variable {e : Element} {le last : Bool} {c : Case} {before after b : Block}
  {left right z : Trail IteratorResizeCallback.State} {t : Memory}
open IteratorStable (empty empty_image)
open TypedArrayFamily (visits_iff)
open TypedArrayVisits (visit visit_iff)
open IteratorSearch (Complete)

def sample (c : Case) (e : Element) : Code Unit Unit :=
  (isolate (empty c.size) (ResizeSequence.mutate (.fill c.write))).bind fun _ =>
    (isolate IteratorSearch.start (pair c e)).bind fun _ => .done ()

def Performed (c : Case) (le : Bool) (e : Element) :=
  ∃ before after left right, Stored c e le before after left right

theorem performed_iff : Performed c le e ↔ Complete c le e :=
  ⟨fun ⟨b,d,x,y,h⟩ => ⟨b,d,x,y,stored_iff.mp h⟩,
    fun ⟨b,d,x,y,h⟩ => ⟨b,d,x,y,stored_iff.mpr h⟩⟩

theorem sampled (ok : Performed c le e) : Trace (sample c e) () () () := by
  obtain ⟨b,d,x,y,h⟩ := ok
  have fill := ResizeSequence.mutates (empty_image e le h.bounds.small) h.initialized
  rw [Trace,Flow.VM.execution_iff,sample,Runs.bind_iff]
  exact ⟨((),c.buffer),(),Flow.Linear.isolate_iff.mpr ⟨fill,rfl⟩,
    Runs.bind_iff.mpr ⟨((x,y),y.heap),(),
      Flow.Linear.isolate_iff.mpr ⟨Flow.VM.execution_iff.mp h.both,rfl⟩,.done⟩⟩

def across (kinds : List Element) (c : Case) : Code Unit Unit :=
  (visit (sample c) kinds).bind fun log => require (log = kinds) (.done ())

theorem across_iff {kinds : List Element} :
    Trace (across kinds c) () () () ↔ ∀ e ∈ kinds, Trace (sample c e) () () () := by
  rw [Trace,Flow.VM.execution_iff,across,Runs.bind_iff]
  constructor
  · rintro ⟨log,⟨⟩,seen,_⟩
    exact (visit_iff.mp (Flow.VM.execution_iff.mpr seen)).2
  · intro visits
    exact ⟨kinds,(),Flow.VM.execution_iff.mp (visit_iff.mpr ⟨rfl,visits⟩),
      require_iff.mpr ⟨rfl,.done⟩⟩

def Batch (xs : List Case) (le : Bool) (kinds : List Element) :=
  Trace (Flow.Series.compile (across kinds) xs) () () () ∧
  ∀ c ∈ xs, TypedArrayFamily.Visits (Performed c le) kinds

theorem batch_iff {xs : List Case} {kinds : List Element} :
    Batch xs le kinds ↔ ∀ c ∈ xs, TypedArrayFamily.Visits (Complete c le) kinds := by
  rw [Batch,TypedArrayVisits.each]
  constructor
  · exact fun ok c m => visits_iff.mpr fun e n => performed_iff.mp (visits_iff.mp (ok.2 c m) e n)
  · intro ok
    have visits : ∀ c ∈ xs, ∀ e ∈ kinds, Performed c le e :=
      fun c m e n => performed_iff.mpr (visits_iff.mp (ok c m) e n)
    exact ⟨fun c m => across_iff.mpr fun e n => sampled (visits c m e n),
      fun c m => visits_iff.mpr (visits c m)⟩

end JsProof.Test262.ResizeSearch
