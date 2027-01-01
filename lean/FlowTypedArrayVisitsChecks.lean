import FlowTypedArrayVisitsTable
import FlowSeries

/-!
A callback can have universal obligations about backing storage in
addition to the result of executing it. Keep these obligations outside
the machine. The table itself executes every row in order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedArrayVisits
open Flow.Linear Objects.TypedArrays TypedArrayFamily
open DataViewFlow (Trace)
variable {X E : Type} {xs : List X} {env : E} {fs : List Factory} {kinds : List Element}


theorem each {step : X → Code Unit Unit} :
    Trace (Flow.Series.compile step xs) () () () ↔
    ∀ x ∈ xs, Trace (step x) () () () := by
  induction xs with
  | nil => exact ⟨fun _ _ h => (nomatch h), fun _ => Flow.VM.execution_iff.mpr .done⟩
  | cons x xs ih =>
    rw [Flow.Series.compile,Trace,Flow.VM.execution_iff,Flow.Runs.bind_iff]
    constructor
    · rintro ⟨⟨⟩,⟨⟩,first,rest⟩ y m
      cases m with
      | head => exact Flow.VM.execution_iff.mpr first
      | tail _ m => exact ih.mp (Flow.VM.execution_iff.mpr rest) _ m
    · intro all
      exact ⟨(),(),Flow.VM.execution_iff.mp (all x (.head _)),
        Flow.VM.execution_iff.mp (ih.mpr fun y m => all y (.tail _ m))⟩

def Across (needs : Factory → Element → Prop) (step : E → Factory → Element → Code Unit Unit)
    (kinds : List Element) (fs : List Factory) :=
  (∀ f ∈ fs, ∀ e ∈ kinds, needs f e) ∧
  ∀ env, Trace (table (step env) kinds fs) () (expected kinds fs) ()

theorem all_steps {step : Factory → Element → Code Unit Unit} :
    Trace (table step kinds fs) () (expected kinds fs) () ↔
    ∀ f ∈ fs, ∀ e ∈ kinds, Trace (step f e) () () () := by
  rw [table_iff (good:=fun f e => Trace (step f e) () () ()) (fun _ _ => Iff.rfl)]
  exact ⟨fun h f m => visits_iff.mp (h.2 f m),
    fun h => ⟨rfl,fun f m => visits_iff.mpr (h f m)⟩⟩

theorem across_iff {step : E → Factory → Element → Code Unit Unit}
    {needs good : Factory → Element → Prop}
    (one : ∀ f e, (needs f e ∧ ∀ env, Trace (step env f e) () () ()) ↔ good f e) :
    Across needs step kinds fs ↔ ∀ f ∈ fs, Visits (good f) kinds := by
  constructor
  · rintro ⟨side,table⟩ f m
    exact visits_iff.mpr fun e n => (one f e).mp ⟨side f m e n,
      fun env => all_steps.mp (table env) f m e n⟩
  · intro h
    have all := fun f m e n => (one f e).mpr (visits_iff.mp (h f m) e n)
    exact ⟨fun f m e n => (all f m e n).1,
      fun env => all_steps.mpr fun f m e n => (all f m e n).2 env⟩

end JsProof.Test262.TypedArrayVisits
