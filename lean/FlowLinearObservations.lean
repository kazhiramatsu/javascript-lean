import FlowClassEvents
import FlowLinearIsolate

/-! An independent receiver per command. Return the observed states
in source order, retaining repeated commands and preserving the exact
end state even when it contains functions. -/
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.Flow.Linear.Observations
variable {C W A : Type} {xs : List C} {x : C} {step : C → Code Unit A} {expected : C → A}

def Collected (step : C → Code Unit A) (expected : C → A) (xs : List C) :=
  VM.Trace expansion (VM.start (Events.compile step xs) ())
    (VM.start (.done (xs.map expected)) ())

theorem nil : Collected step expected [] := VM.execution_iff.mpr .done

theorem cons :
    Collected step expected (x::xs) ↔
      Runs machine (step x) () (expected x) () ∧ Collected step expected xs := by
  unfold Collected
  rw [VM.execution_iff,Events.cons,List.map_cons,VM.execution_iff]
  constructor
  · rintro ⟨v,⟨⟩,ys,first,rest,eq⟩
    obtain ⟨rfl,rfl⟩ := List.cons.inj eq
    exact ⟨first,rest⟩
  · rintro ⟨first,rest⟩
    exact ⟨_,(),_,first,rest,rfl⟩

theorem all :
    Collected step expected xs ↔ ∀ x ∈ xs, Runs machine (step x) () (expected x) () := by
  induction xs with
  | nil => exact ⟨fun _ _ h => (nomatch h),fun _ => nil⟩
  | cons x tail ih =>
    rw [cons,ih]
    constructor
    · rintro ⟨first,rest⟩ y hy
      cases hy with
      | head => exact first
      | tail _ m => exact rest _ m
    · exact fun h => ⟨h _ (.head _),fun y m => h y (.tail _ m)⟩

def Preserved (init : C → W) (op : C → Code W Unit) (xs : List C) :=
  Collected (fun c => isolate (init c) (op c)) (fun c => ((),init c)) xs

theorem preserved_iff {init : C → W} {op : C → Code W Unit} :
    Preserved init op xs ↔ ∀ c ∈ xs, VM.Trace expansion (VM.start (op c) (init c))
      (VM.start (.done ()) (init c)) := by
  rw [Preserved,all]
  exact ⟨fun h c m => VM.execution_iff.mpr (isolate_iff.mp (h c m)).1,
    fun h c m => isolate_iff.mpr ⟨VM.execution_iff.mp (h c m),rfl⟩⟩

end JsProof.Flow.Linear.Observations
