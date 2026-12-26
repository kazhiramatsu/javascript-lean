import ValueComplete

/- Exact classification by contract validity, isolation and domain.
   These theorems expose the converse of each executable verdict. -/
set_option backward.match.sparseCases false

namespace JsProof.Values

theorem analyze_unsupported_iff (f : Function) :
    analyze f = .unsupported ↔ f.body.all Atom.supported ≠ true := by
  constructor
  · intro eq
    have h := analyze_sound f
    rw [eq] at h
    exact h
  · intro no
    rw [analyze,ite_eq_right no]

variable {f : Function}

theorem analyze_proved_iff (ok : f.body.all Atom.supported = true) :
    (∃ x, analyze f = .proved x) ↔ Valid f := by
  constructor
  · rintro ⟨x,eq⟩
    have h := analyze_sound f
    rw [eq] at h
    exact h.2.1
  · intro valid
    obtain ⟨inhabited,agrees⟩ := (valid_iff ok).mp valid
    rw [analyze,ite_eq_left ok]
    cases sample : findSample f.admits candidates with
    | none => exact False.elim (empty_domain sample inhabited)
    | some x =>
      refine ⟨x,?_⟩
      dsimp only
      rw [ite_eq_left agrees]

theorem analyze_refuted_iff (ok : f.body.all Atom.supported = true) :
    (∃ y, analyze f = .refuted y) ↔ (∃ x, Admits f x) ∧ Pure f ∧ ¬ Valid f := by
  have claim := analyze_sound f
  constructor
  · rintro ⟨y,h⟩
    rw [h] at claim
    exact ⟨⟨y,claim.1.1⟩,claim.2⟩
  · rintro ⟨inhabited,pure,invalid⟩
    cases eq : analyze f <;> rw [eq] at claim
    · exact False.elim (invalid claim.2.1)
    · exact ⟨_,rfl⟩
    · exact False.elim (claim.2.2 pure)
    · exact False.elim (claim inhabited)
    · exact False.elim (claim ok)
    · exact False.elim (analyze_resolved f eq)

theorem analyze_blocked_iff (ok : f.body.all Atom.supported = true) :
    (∃ y, analyze f = .blocked y) ↔ ¬ Pure f := by
  have claim := analyze_sound f
  constructor
  · rintro ⟨y,h⟩
    rw [h] at claim
    exact claim.2.2
  · intro external
    cases eq : analyze f <;> rw [eq] at claim
    · exact False.elim (external claim.2.2)
    · exact False.elim (external claim.2.1)
    · exact ⟨_,rfl⟩
    · exact False.elim (external (fun x hx => False.elim (claim ⟨x,hx⟩)))
    · exact False.elim (claim ok)
    · exact False.elim (analyze_resolved f eq)

theorem analyze_empty_iff (ok : f.body.all Atom.supported = true) :
    analyze f = .empty ↔ ¬ ∃ x, Admits f x := by
  constructor
  · intro eq
    have h := analyze_sound f
    rw [eq] at h
    exact h
  · intro empty
    rw [analyze,ite_eq_left ok]
    cases sample : findSample f.admits candidates with
    | none => rfl
    | some x => exact False.elim (empty ⟨x,(admits_check _ _).mp (found_sample sample)⟩)

end JsProof.Values
