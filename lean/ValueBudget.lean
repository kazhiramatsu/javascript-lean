import ValueCostExact
import ValueEquivalence
import ValueSpec

/- The least uniform fuel for a supported function. A zero requirement
   denotes an empty admitted domain. Termination includes reaching a
   prototype boundary, so the postcondition and purity still matter. -/
set_option backward.match.sparseCases false

namespace JsProof.Values

private def maximumCost (cost : Shape → Nat) : List Shape → Nat
  | [] => 0
  | s :: rest => max (cost s) (maximumCost cost rest)

private theorem maximumCost_le (cost : Shape → Nat) (ss : List Shape) (n : Nat) :
    maximumCost cost ss ≤ n ↔ ∀ s ∈ ss, cost s ≤ n := by
  induction ss with
  | nil =>
    constructor
    · intro _ _ h; cases h
    · intro _; exact Nat.zero_le _
  | cons s rest ih =>
    rw [maximumCost, Nat.max_le, ih]
    constructor
    · intro h t member
      rcases List.mem_cons.mp member with rfl | tail
      · exact h.1
      · exact h.2 t tail
    · intro h
      exact ⟨h s (.head _), fun t tail => h t (.tail _ tail)⟩

private theorem maximumCost_attained (cost : Shape → Nat) (ss : List Shape)
    (pos : 0 < maximumCost cost ss) :
    ∃ s ∈ ss, cost s = maximumCost cost ss := by
  induction ss with
  | nil => exact False.elim (Nat.lt_irrefl 0 pos)
  | cons s rest ih =>
    cases Nat.le_total (cost s) (maximumCost cost rest) with
    | inl le =>
      have same : maximumCost cost (s :: rest) = maximumCost cost rest :=
        Nat.max_eq_right le
      rw [same] at pos
      obtain ⟨t, member, eq⟩ := ih pos
      exact ⟨t, .tail _ member, eq.trans same.symm⟩
    | inr le => exact ⟨s, .head _, (Nat.max_eq_left le).symm⟩

def Function.costOnShape (f : Function) (s : Shape) : Nat :=
  if f.allows s then (symbolic s).cost f.body else 0

def Function.budget (f : Function) : Nat :=
  maximumCost f.costOnShape shapes

variable {f : Function} {n : Nat}

theorem Function.budget_le_bound (f : Function) : f.budget ≤ f.body.bound := by
  rw [budget, maximumCost_le]
  intro s _
  rw [costOnShape]
  split
  · exact cost_le_bound _ _
  · exact Nat.zero_le _

-- The forward implication uses shape coverage. The converse needs a
-- well-formed representative of every shape admitted by the guard.
theorem Function.budget_le_iff (ok : f.body.all Atom.supported = true) :
    f.budget ≤ n ↔ ∀ x, Admits f x → (concrete x).cost f.body ≤ n := by
  rw [budget, maximumCost_le]
  constructor
  · intro h x hx
    have le := h x.shape (covers x)
    rw [costOnShape, ite_eq_left ((admits_iff f x).mp hx).2] at le
    rw [cost_exact x ok]
    exact le
  · intro h s hs
    rw [costOnShape]
    split
    next allowed =>
      obtain ⟨x, _, wf, eq⟩ := sample_exists hs
      have adm : Admits f x := (admits_iff f x).mpr ⟨wf, by rw [eq]; exact allowed⟩
      have le := h x adm
      rw [cost_exact x ok, eq] at le
      exact le
    · exact Nat.zero_le _

theorem Function.budget_attained (ok : f.body.all Atom.supported = true)
    (positive : 0 < f.budget) :
    ∃ x, Admits f x ∧ (concrete x).cost f.body = f.budget := by
  obtain ⟨s, hs, eq⟩ := maximumCost_attained f.costOnShape shapes positive
  change f.costOnShape s = f.budget at eq
  obtain ⟨x, _, wf, shape⟩ := sample_exists hs
  rw [costOnShape] at eq
  split at eq
  next allowed =>
    refine ⟨x, (admits_iff f x).mpr ⟨wf, by rw [shape]; exact allowed⟩, ?_⟩
    rw [cost_exact x ok, shape, eq]
  · rw [← eq] at positive
    exact False.elim (Nat.lt_irrefl _ positive)

theorem Function.budget_pos_iff (ok : f.body.all Atom.supported = true) :
    0 < f.budget ↔ ∃ x, Admits f x := by
  constructor
  · intro pos
    obtain ⟨x, hx, _⟩ := budget_attained ok pos
    exact ⟨x, hx⟩
  · rintro ⟨x, hx⟩
    have enough := (budget_le_iff ok).mp (Nat.le_refl f.budget) x hx
    exact Nat.lt_of_lt_of_le (cost_pos _ _) enough

theorem Function.budget_iff (ok : f.body.all Atom.supported = true) :
    f.budget ≤ n ↔ ∀ x, Admits f x →
      drive (concrete x) n (.visit f.body []) = some ((concrete x).eval f.body) := by
  rw [budget_le_iff ok]
  constructor
  · intro h x hx; exact drive_cost_iff.mpr ⟨h x hx, rfl⟩
  · intro h x hx; exact (drive_cost_iff.mp (h x hx)).1

theorem Function.budget_exhausted_iff (ok : f.body.all Atom.supported = true) :
    n < f.budget ↔ ∃ x, Admits f x ∧ drive (concrete x) n (.visit f.body []) = none := by
  constructor
  · intro small
    obtain ⟨x, hx, eq⟩ := budget_attained ok (Nat.zero_lt_of_lt small)
    exact ⟨x, hx, drive_none_iff.mpr (by rw [eq]; exact small)⟩
  · rintro ⟨x, hx, exhausted⟩
    exact Nat.lt_of_lt_of_le (drive_none_iff.mp exhausted)
      ((budget_le_iff ok).mp (Nat.le_refl f.budget) x hx)

-- This form connects a checked resource setting to the original contract,
-- including its non-empty precondition.
theorem Function.budget_valid_iff (ok : f.body.all Atom.supported = true) :
    Valid f ∧ f.budget ≤ n ↔ (∃ x, Admits f x) ∧
      ∀ x, Admits f x → drive (concrete x) n (.visit f.body []) = some (f.post.result x) := by
  rw [budget_le_iff ok]
  constructor
  · rintro ⟨valid, le⟩
    exact ⟨valid.1, fun x hx => drive_cost_iff.mpr ⟨le x hx, exec_iff.mp (valid.2 x hx)⟩⟩
  · rintro ⟨nonempty, h⟩
    exact ⟨⟨nonempty, fun x hx => exec_iff.mpr (drive_cost_iff.mp (h x hx)).2⟩,
      fun x hx => (drive_cost_iff.mp (h x hx)).1⟩

end JsProof.Values
