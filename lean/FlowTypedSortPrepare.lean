import Test262TypedSort
import FlowTypedColumnPrepare
import FlowTypedCtorNewSource
import FlowTypedChangeLookup

/-! Use the parsed source to select either the direct or the helper
constructor. Resolve sort and check the argument before validating
the view and taking a snapshot of the values. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSortComposition
open TypedSort
open TypedArrayFamily (Family Factory Features)
open Objects.TypedArrays (Element Witness)
open Objects.DataViews (Admits Update History)
open TypedArrayStates (Layout target targetId)
open Objects.ArraySort (Keyer)
open ByteConversions (Column)
open Flow.Linear (Code)
open DataViewFlow (Trace)
variable {e : Element} {f : Factory} {le via : Bool} {n : Nat} {l : Layout} {w : Witness}
  {c : Comparator} {key : Keyer} {xs ys : Column} {s t : Objects.DataViews.History} {r : TypedSort.Row}
open TypedChangeComposition (Inherited inherited_iff silent_iff)
open TypedArrayBrandComposition (applied applied_eq)
open TypedColumn (input Built)
open TypedColumnPlans (writes writes_iff)
open TypedCtorNewComposition (acquire acquire_iff)
open TypedArrayFactoryComposition (build build_iff followed)
open Flow.Linear (snapshot isolate isolate_iff require require_iff)

def create (via : Bool) (xs : Column) (e : Element) (f : Factory) (le : Bool) :
    Code Unit (Column × Objects.DataViews.History) :=
  (acquire e (input via xs)).bind fun _ =>
  (build ((input via xs).sample e).request e f).bind fun view =>
    require (view.length = some xs.length)
      (isolate [] (writes view le 0 xs))

theorem create_iff : Trace (create via xs e f le) () (ys,t) () ↔ Built via xs ys e f le t := by
  rw [create,followed,acquire_iff]
  constructor
  · rintro ⟨start,run⟩
    obtain ⟨_,⟨⟩,made,body⟩ := Flow.Runs.bind_iff.mp (Flow.VM.execution_iff.mp run)
    obtain ⟨ready,rfl⟩ := build_iff.mp (Flow.VM.execution_iff.mpr made)
    obtain ⟨length,written⟩ := require_iff.mp body
    exact ⟨start,ready,length,writes_iff.mp (Flow.VM.execution_iff.mpr (isolate_iff.mp written).1)⟩
  · intro ok
    exact ⟨ok.source,Flow.VM.execution_iff.mpr (Flow.Runs.bind_iff.mpr
      ⟨_,(),Flow.VM.execution_iff.mp (build_iff.mpr ⟨ok.allocated,rfl⟩),require_iff.mpr
        ⟨ok.size,isolate_iff.mpr ⟨Flow.VM.execution_iff.mp (writes_iff.mpr ok.writes),rfl⟩⟩⟩)⟩

theorem prepared :
    Trace (create true xs e f le) () (ys,t) () ↔
    Trace (TypedColumnPlans.prepare xs e f le) () (ys,t) () :=
  create_iff.trans TypedColumnPlans.prepared_iff.symm

def Opened (c : Comparator) (l : Layout) (n : Nat) :=
  let state := l.store (.live n)
  Inherited "sort" method.id l ∧
  Trace (snapshot state (applied (.object method.id) target c.args)) () none () ∧
  TypedArrayBrands.comparatorOK state c.args = true ∧
  Trace (Flow.TypedValidation.enter state.slots state.load target) () (.normal (l.record (.live n))) ()

theorem opened_iff : Opened c l n ↔ Opens c l n := by
  unfold Opened Opens
  dsimp only
  exact and_congr inherited_iff (and_congr (silent_iff (applied_eq ..)) (and_congr Iff.rfl Flow.TypedValidation.enter_iff))

end JsProof.Test262.TypedSortComposition
