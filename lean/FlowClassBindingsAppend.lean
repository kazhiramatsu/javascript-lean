import FlowClassBindingsElements

/-! A normal prefix feeds its state to the remainder. A thrown prefix
    exposes the pre-existing effects to the enclosing rescue. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.ClassBindings.BindingFlow
open Values Objects
open Flow (Runs)
open Flow.Effect (Implements)

variable {α : Type} {stage : α → Task Boundary} {xs ys : List α}
  {s t : State} {b : Boundary}

theorem append_runs :
    Runs machine (chain stage (xs ++ ys)) s b t ↔
      ∃ first u, Runs machine (chain stage xs) s first u ∧
        Runs machine (proceed (chain stage ys) first) u b t := by
  induction xs generalizing s with
  | nil =>
    constructor
    · exact fun ran => ⟨.normal s,s,.read .done,ran⟩
    · rintro ⟨_,_,empty,ran⟩
      have last := Runs.read_iff.mp empty
      cases last
      exact ran
  | cons x xs ih =>
    rw [List.cons_append,chain,Runs.bind_iff]
    constructor
    · rintro ⟨first,u,left,right⟩
      cases first with
      | normal =>
        obtain ⟨mid,v,rest,last⟩ := ih.mp right
        exact ⟨mid,v,Runs.bind_iff.mpr ⟨_,_,left,rest⟩,last⟩
      | thrown =>
        cases right
        exact ⟨_,_,Runs.bind_iff.mpr ⟨_,_,left,.done⟩,.done⟩
    · rintro ⟨mid,v,head,last⟩
      obtain ⟨status,u,one,more⟩ := Runs.bind_iff.mp head
      refine ⟨status,u,one,?_⟩
      cases status with
      | normal => exact ih.mpr ⟨mid,v,more,last⟩
      | thrown => cases more; exact last

theorem append_iff :
    Evaluates (chain stage (xs ++ ys)) s b t ↔
      ∃ first u, Evaluates (chain stage xs) s first u ∧
        Evaluates (proceed (chain stage ys) first) u b t := by
  rw [Evaluates,Flow.VM.execution_iff,append_runs]
  constructor
  · rintro ⟨_,_,head,last⟩
    exact ⟨_,_,Flow.VM.execution_iff.mpr head,Flow.VM.execution_iff.mpr last⟩
  · rintro ⟨_,_,head,last⟩
    exact ⟨_,_,Flow.VM.execution_iff.mp head,Flow.VM.execution_iff.mp last⟩

theorem skips_tail {d xs} (stopped : Evaluates (elements d xs) s (.thrown t) t)
    (rest : List Element) :
    Evaluates (elements d (xs ++ rest)) s (.thrown t) t :=
  append_iff.mpr ⟨_,_,stopped,Flow.VM.execution_iff.mpr .done⟩

end JsProof.Test262.ClassBindings.BindingFlow
