import FlowAsyncParamsBind

/-! Body checks run in order against the completed parameter scope.
    A failed comparison is retained but later comparisons and the
    terminal count increment are skipped. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncParamsComposition
open AsyncParams (World Evaluation Binding Globals Param Term Fault Native Listener)
open AsyncDelegate (Machine Step Turn)
open Flow (Runs)

open AsyncParams (Check Body Comparison)

def compareOne (g : Globals) (names : List String) (x : Check) :
    Code (Except Fault Comparison) :=
  .read fun s =>
    match AsyncParams.read g names s.scope x.name with
    | .error e => .done (.error e)
    | .ok a => .read fun w =>
      match AsyncParams.eval g names w.scope x.expected with
      | .error e => .done (.error e)
      | .ok b => .done (.ok ⟨a,b⟩)

variable {g : Globals} {names : List String} {xs : List Check} {s t : Frame}

theorem comparison_iff {x : Check} {result : Except Fault Comparison} :
    Runs machine (compareOne g names x) s result t ↔
      AsyncParams.compare g names s.scope x = result ∧ s = t := by
  rw [compareOne,Runs.read_iff,AsyncParams.compare]
  cases AsyncParams.read g names s.scope x.name with
  | error => exact Runs.done_iff
  | ok =>
    rw [Runs.read_iff]
    cases AsyncParams.eval g names s.scope x.expected <;> exact Runs.done_iff

def checks (g : Globals) (names : List String) : List Check → Code Body
  | [] => .done ⟨[],none⟩
  | x::xs =>
    (compareOne g names x).bind fun
      | .error e => .done ⟨[],some e⟩
      | .ok c =>
        if c.ok then (checks g names xs).bind fun b => .done {b with checks := c::b.checks}
        else .done ⟨[c],some .test⟩

theorem checks_iff {b : Body} : Runs machine (checks g names xs) s b t ↔
    AsyncParams.executeBody g names s.scope xs = b ∧ s = t := by
  induction xs generalizing b t with
  | nil => exact Runs.done_iff
  | cons x xs ih =>
    rw [checks,Runs.bind_iff,AsyncParams.executeBody]
    constructor
    · rintro ⟨result,u,first,tail⟩
      obtain ⟨eq,rfl⟩ := comparison_iff.mp first
      rw [eq]
      cases result with
      | error => exact Runs.done_iff.mp tail
      | ok c =>
        cases good : c.ok with
        | false => simp only [good,Bool.false_eq_true,ite_false] at tail ⊢; exact Runs.done_iff.mp tail
        | true =>
          simp only [good,ite_true] at tail ⊢
          obtain ⟨later,_,ran,done⟩ := Runs.bind_iff.mp tail
          obtain ⟨rfl,rfl⟩ := ih.mp ran
          exact Runs.done_iff.mp done
    · rintro ⟨rfl,rfl⟩
      refine ⟨_,_,comparison_iff.mpr ⟨rfl,rfl⟩,?_⟩
      cases AsyncParams.compare g names s.scope x with
      | error => exact .done
      | ok c =>
        cases good : c.ok with
        | false => simp only [good,Bool.false_eq_true,ite_false]; exact .done
        | true =>
          simp only [good,ite_true]
          exact Runs.bind_iff.mpr ⟨_,_,ih.mpr ⟨rfl,rfl⟩,.done⟩

end JsProof.Test262.AsyncParamsComposition
