import FlowClassRegExpNamedFile

/-! Recover an object initializer with its exact allocation and field
    effects. Only a regular expression literal extends the private slot table. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpClosures.ClosureFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine)

theorem construct_iff {init x v y} :
    Runs machine (construct init) x v y ↔ Created x init v y := by
  constructor
  · intro ran
    rw [Flow.Linear.runs_iff,construct_effect] at ran
    exact created ran
  intro made
  cases made with
  | object fresh fields =>
    exact .bind (heap.frame.mpr ⟨_,Flow.Linear.runs_iff.mpr (congrArg some fresh),rfl⟩)
      (.bind (entries_iff.mpr fields) .done)
  | value term =>
    exact heap.frame.mpr ⟨_,Flow.Linear.runs_iff.mpr (by rw [value_effect]; exact term),rfl⟩
  | function fresh =>
    exact .bind (Flow.Linear.runs_iff.mpr (by rw [function_effect,fresh])) .done
  | regexp fresh =>
    exact .bind (heap.frame.mpr
      ⟨_,Flow.Linear.runs_iff.mpr (by rw [RegExpArray.ArrayFlow.create_effect]; exact congrArg some fresh),rfl⟩)
      (Runs.read_iff.mpr (Runs.write_iff.mpr .done))

end JsProof.Test262.RegExpClosures.ClosureFlow
