import JModelSeriesData

/-!
Weaken a local guard without changing any proposed intermediate state. Relate each accepted schedule to an executable fold, and isolated repeated checks to a boolean traversal.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorSchedule
open Series Flow
variable {H L : Type} {s t : H} {xs : List L} {ticket : List (L × H)}
  {p q : H → L → H → Prop} {check : H → L → Prop}

theorem same_proposal (less : ∀ {s x t}, p s x t → q s x t)
    (ok : Runs (system p) (play ticket) s () t) :
    Runs (system q) (play ticket) s () t := by
  induction ticket generalizing s with
  | nil =>
    have eq := Runs.done_iff.mp ok
    exact Runs.done_iff.mpr eq
  | cons pair more ih =>
    obtain ⟨x,h⟩ := pair
    obtain ⟨one,rest⟩ := Series.ticket.mp ok
    exact Series.ticket.mpr ⟨less one,ih rest⟩

theorem project (less : ∀ {s x t}, p s x t → q s x t) (ok : Series.Path p s xs t) : Series.Path q s xs t := by
  obtain ⟨proposal,labels,ran⟩ := ok
  exact ⟨proposal,labels,same_proposal less ran⟩

theorem fold {run : H → List L → Option H} {step : H → L → Option H}
    (one : ∀ {s x t}, p s x t ↔ step s x = some t)
    (empty : ∀ h, run h [] = some h)
    (more : ∀ h x xs, run h (x::xs) = (step h x).bind fun u => run u xs) :
    Series.Path p s xs t ↔ run s xs = some t := by
  induction xs generalizing s with
  | nil => rw [Series.empty,empty,Option.some.injEq]
  | cons x xs ih =>
    rw [Series.cons,more]
    constructor
    · rintro ⟨u,first,rest⟩
      rw [one.mp first,Option.bind_some]
      exact ih.mp rest
    · intro ok
      cases first : step s x with
      | none => rw [first] at ok; cases ok
      | some u =>
        rw [first,Option.bind_some] at ok
        exact ⟨u,one.mpr first,ih.mpr ok⟩

theorem all {run : List L → Bool} {one : L → Bool}
    (entry : ∀ {x}, check s x ↔ one x = true)
    (empty : run [] = true)
    (more : ∀ x xs, run (x::xs) = (one x && run xs)) :
    Inspect check s xs ↔ run xs = true := by
  induction xs with
  | nil => exact ⟨fun _ => empty,fun _ => inspect_empty⟩
  | cons x xs ih => rw [inspect_cons,more,Bool.and_eq_true_iff,entry,ih]

end JsProof.JSCert.Registered.IteratorSchedule
