import FlowSmallStepComplete
import FlowRequestInvariant

/-!
Finite prefixes of the transition system coincide with the requests
of the interpreter, including the last visit before a blocked step.
No return value or terminal state is needed for the forward direction.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Flow.SmallStep

open Conditions
variable {S : Type} {model : SmallStep S} {s t u v : S} {i j n : Nat}

theorem Path.visit (path : model.Path s t n) :
    Visits model.machine.expand (start S) s () t := by
  induction path with
  | here => exact .here
  | next edge _ ih =>
    apply Visits.inside
    apply Visits.read
    rw [edge.step]
    exact .write ih

def reached (model : SmallStep S) (s : S) (_ : Unit) (t : S) :=
  ∃ n, model.Path s t n

theorem invariant (model : SmallStep S) (s : S) :
    RequestInvariant.Closed model.machine.expand (model.reached s) := by
  rintro ⟨⟩ t ⟨n,path⟩
  change RequestInvariant.localCalls model.machine.expand (model.reached s) (model.next t) t
  cases final : model.final t with
  | true =>
    rw [stop final]
    trivial
  | false =>
    cases going : model.advance t with
    | none =>
      rw [blocked final going]
      trivial
    | some u =>
      have edge : model.Edge t u := ⟨final,going⟩
      rw [edge.step]
      exact ⟨⟨_,path.append (.next edge .here)⟩,fun _ _ _ => trivial⟩

theorem visit_iff :
    Visits model.machine.expand (start S) s () t ↔ ∃ n, model.Path s t n := by
  have localOk : RequestInvariant.localCalls model.machine.expand (model.reached s) (start S) s :=
    ⟨⟨0,.here⟩,fun _ _ _ => trivial⟩
  exact ⟨RequestInvariant.safe_of_local (invariant model s) localOk () t,
    fun ⟨_,path⟩ => path.visit⟩

theorem permitted_iff (allow : S → Prop) :
    Runs ⟨model.machine.expand, fun _ => allow⟩ (start S) s () t ↔
      ((∃ n, model.Path s t n) ∧ model.final t = true) ∧
      ∀ u k, model.Path s u k → allow u := by
  rw [Runs.policy_iff]
  constructor
  · rintro ⟨ran,sites⟩
    exact ⟨runs_iff.mp ran,fun _ _ path => sites () _ path.visit⟩
  · rintro ⟨out,allowed⟩
    refine ⟨runs_iff.mpr out,?_⟩
    rintro ⟨⟩ u hit
    obtain ⟨k,path⟩ := visit_iff.mp hit
    exact allowed u k path

end JsProof.Flow.SmallStep
