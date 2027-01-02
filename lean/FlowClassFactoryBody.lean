import FlowClassFactoryAssign

/-! Assignments to the prototype and the instance use the same series plan. A cut retains the exact heap and both method tables. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringFactory.FactoryFlow
open Objects
open Values (Datum)
open Flow (Runs)
open Flow.Linear (machine)
open StringScripts (World getter)
open StringScripts.StringFlow (V allocate)
open StringCalls (remember)

abbrev body (i : ObjectId) (arg : Datum) := Flow.Series.compile (assignment i arg)

theorem body_iff {i arg xs f u} : Runs machine (body i arg xs) f () u ↔ Applied i arg f xs u := by
  induction xs generalizing f with
  | nil =>
    constructor
    · intro ran; cases ran; exact .done
    intro ok; cases ok; exact .done
  | cons a xs ih =>
    rw [body,Flow.Series.cons]
    constructor
    · rintro ⟨_,first,last⟩
      obtain ⟨_,_,_,init,set,rfl⟩ := assignment_iff.mp first
      exact .step init set (ih.mp last)
    intro ok
    cases ok with
    | step init set tail =>
      exact ⟨_,assignment_iff.mpr ⟨_,_,_,init,set,rfl⟩,ih.mpr tail⟩

theorem append {i arg f xs ys u} :
    Applied i arg f (xs ++ ys) u ↔ ∃ t, Applied i arg f xs t ∧ Applied i arg t ys u := by
  rw [← body_iff,body,Flow.Series.append]
  exact ⟨fun ⟨_,a,b⟩ => ⟨_,body_iff.mp a,body_iff.mp b⟩,
         fun ⟨_,a,b⟩ => ⟨_,body_iff.mpr a,body_iff.mpr b⟩⟩

theorem applied_iff {i arg f xs u} : apply i arg f xs = some u ↔ Applied i arg f xs u := by
  refine ⟨applied,?_⟩
  intro ok
  induction ok with
  | done => rfl
  | step init write _ ih =>
    rw [apply,initialized_iff.mpr init]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [Strings.Member.write_iff.mpr (.assignment write)]
    exact ih

end JsProof.Test262.StringFactory.FactoryFlow
