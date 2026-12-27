import Test262AsyncGeneratorBrandEngine

/-!
The checker uses the number of registered reactions. Acceptance entails an actual permutation of those sites. This gives the converse direction without placing a numeric bound on the operational semantics.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncGeneratorBrand
theorem checked_ok {n : Nat} {js : List Job} (h : checked n js = true) :
    ∀ j ∈ js, verified n j = true := by
  induction js with
  | nil => intro _ x; cases x
  | cons j js ih =>
    rw [checked,Bool.and_eq_true] at h
    intro k mem
    cases mem with
    | head => exact h.1
    | tail _ seen => exact ih h.2 k seen

theorem test_count (i : Nat) (cs : List Call) : (tests i cs).length = cs.length := by
  induction cs generalizing i with
  | nil => rfl
  | cons c cs ih => rw [tests,List.length_cons,List.length_cons,ih]

theorem element_count (i : Nat) (cs : List Call) : (elements i cs).length = cs.length := by
  induction cs generalizing i with
  | nil => rfl
  | cons c cs ih => rw [elements,List.length_cons,List.length_cons,ih]

theorem Program.count (p : Program) :
    p.sites.length = p.calls.length + p.calls.length + 2 := by
  rw [sites,List.length_append,List.length_append,List.length_map,List.length_map,
    test_count,element_count,Nat.add_assoc]
  rfl

structure Completed (p : Program) (js : List Job) (t : World) : Prop where
  reported : t.data.actor.reports = [Async.undef]
  checked : ∀ j ∈ js, verified p.calls.length j = true
  visited : List.Perm (js.map tag) p.sites
  cost : js.length = p.sites.length

theorem completed {p : Program} {s t : World} {js : List Job}
    (h : AsyncEdge.Execution p.driver s js t) : Completed p js t := by
  have ok := h.accepted.1
  change p.accept t.data = true at ok
  rw [Program.accept,observed h,Bool.and_eq_true,Bool.and_eq_true] at ok
  have allVisited := covered_order ok.2
  exact ⟨of_decide_eq_true ok.1.1,checked_ok ok.1.2,allVisited,
    (List.length_map tag).symm.trans allVisited.length_eq⟩

theorem Program.check_iff (p : Program) : p.check = true ↔ p.Passes := by
  constructor
  · exact AsyncEdge.Driver.checked
  · rintro ⟨s,js,t,h⟩
    have run := (h.replay _).mpr (Nat.le_of_eq (completed h).cost)
    rw [check,AsyncEdge.Driver.check,run,Option.any_some]
    exact decide_eq_true h.accepted

theorem Program.refuted {p : Program} (bad : p.check = false) : ¬ p.Passes :=
  fun h => Bool.false_ne_true (bad.symm.trans (p.check_iff.mpr h))

end JsProof.Test262.AsyncGeneratorBrand
