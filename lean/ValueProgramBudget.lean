import ValueBudgetClaim
import ValueCertificate

/- A single invocation budget shared by all declarations in a module.
   Every function, including a private one, starts with the full budget.
   The original ticket keeps its source-derived structural bound. -/
set_option backward.match.sparseCases false

namespace JsProof.Values

def Program.budget : Program → Nat
  | [] => 0
  | f :: rest => max f.budget (Program.budget rest)

variable {p : Program} {n : Nat} {file source spec : String}
  {f : Function} {t : Ticket} {ts : List Ticket}

theorem Program.budget_le_iff : p.budget ≤ n ↔ ∀ f ∈ p, f.budget ≤ n := by
  induction p with
  | nil =>
    constructor
    · intro _ _ h; cases h
    · intro _; exact Nat.zero_le _
  | cons f fs ih =>
    rw [budget, Nat.max_le, ih]
    constructor
    · intro le g mem
      rcases List.mem_cons.mp mem with rfl | tail
      · exact le.1
      · exact le.2 g tail
    · intro h
      exact ⟨h f (.head _), fun g tail => h g (.tail _ tail)⟩

theorem Program.budget_attained (pos : 0 < p.budget) :
    ∃ f ∈ p, f.budget = p.budget := by
  induction p with
  | nil => exact False.elim (Nat.lt_irrefl 0 pos)
  | cons f fs ih =>
    cases Nat.le_total f.budget (Program.budget fs) with
    | inl le =>
      have same : Program.budget (f :: fs) = Program.budget fs := Nat.max_eq_right le
      rw [same] at pos
      obtain ⟨g, mem, eq⟩ := ih pos
      exact ⟨g, .tail _ mem, eq.trans same.symm⟩
    | inr le => exact ⟨f, .head _, (Nat.max_eq_left le).symm⟩

theorem Bound.budget_iff (h : Bound file source spec p)
    (small : source.utf8ByteSize ≤ 9007199254740991) :
    p.budget ≤ n ↔ ∀ f ∈ p, ∀ x, Admits f x →
      drive (concrete x) n (.visit f.body []) = some (f.actual x) := by
  rw [Program.budget_le_iff]
  constructor
  · intro le f mem
    exact (Function.budget_iff (h.supported small mem)).mp (le f mem)
  · intro done f mem
    exact (Function.budget_iff (h.supported small mem)).mpr (done f mem)

-- A single concrete invocation witnesses every strict underestimate.
theorem Bound.budget_attained (h : Bound file source spec p)
    (small : source.utf8ByteSize ≤ 9007199254740991) (pos : 0 < p.budget) :
    ∃ f ∈ p, ∃ x, Admits f x ∧ (concrete x).cost f.body = p.budget := by
  obtain ⟨f, mem, eq⟩ := Program.budget_attained pos
  obtain ⟨x, hx, cost⟩ :=
    Function.budget_attained (h.supported small mem) (by rw [eq]; exact pos)
  exact ⟨f, mem, x, hx, cost.trans eq⟩

theorem Bound.budget_exhausted_iff (h : Bound file source spec p)
    (small : source.utf8ByteSize ≤ 9007199254740991) :
    n < p.budget ↔ ∃ f ∈ p, ∃ x, Admits f x ∧ drive (concrete x) n (.visit f.body []) = none := by
  constructor
  · intro short
    obtain ⟨f, mem, x, hx, cost⟩ := h.budget_attained small (Nat.zero_lt_of_lt short)
    exact ⟨f, mem, x, hx, drive_none_iff.mpr (by rw [cost]; exact short)⟩
  · rintro ⟨f, mem, x, hx, exhausted⟩
    apply Nat.lt_of_not_ge
    intro le
    have done := (h.budget_iff small).mp le f mem x hx
    rw [exhausted] at done
    cases done

theorem Bound.budget_valid_iff (h : Bound file source spec p)
    (small : source.utf8ByteSize ≤ 9007199254740991) :
    Verified file source spec ∧ p.budget ≤ n ↔ ∀ f ∈ p,
      (∃ x, Admits f x) ∧ ∀ x, Admits f x →
        drive (concrete x) n (.visit f.body []) = some (f.post.result x) := by
  rw [Program.budget_le_iff]
  constructor
  · rintro ⟨⟨q, other, valid⟩, le⟩
    cases h.unique other
    intro f mem
    exact (Function.budget_valid_iff (h.supported small mem)).mp ⟨valid f mem, le f mem⟩
  · intro run
    have both : ∀ f ∈ p, Valid f ∧ f.budget ≤ n := fun f mem =>
      (Function.budget_valid_iff (h.supported small mem)).mpr (run f mem)
    exact ⟨⟨p, h, fun f mem => (both f mem).1⟩, fun f mem => (both f mem).2⟩

theorem Checks.budget_le (checked : Checks f t) : f.budget ≤ t.bound := by
  rw [checked.bound]
  exact f.budget_le_bound

-- Preserve the declaration, conclusion and original observation fields
-- when replaying with either fuel setting.
structure ReplayBudget (f : Function) (t : Ticket) (n : Nat) : Prop where
  checks : Checks f t
  ticket_enough : f.budget ≤ t.bound
  shared_enough : f.budget ≤ n
  ticket_run : BudgetClaim f t.bound t.answer
  shared_run : BudgetClaim f n t.answer

theorem Inventory.budgets (inventory : Inventory p ts) (h : Bound file source spec p)
    (small : source.utf8ByteSize ≤ 9007199254740991) :
    (∀ f ∈ p, ∃ t ∈ ts, ReplayBudget f t p.budget) ∧
    (∀ t ∈ ts, ∃ f ∈ p, ReplayBudget f t p.budget) := by
  have pair : ∀ f ∈ p, ∀ t, Checks f t → ReplayBudget f t p.budget := by
    intro f mem t check
    have ok := h.supported small mem
    have le := Program.budget_le_iff.mp (Nat.le_refl p.budget) f mem
    exact ⟨check, check.budget_le, le, budget_claim ok check.result check.budget_le,
      budget_claim ok check.result le⟩
  constructor
  · intro f mem
    obtain ⟨t, seen, check⟩ := inventory.functions f mem
    exact ⟨t, seen, pair f mem t check⟩
  · intro t seen
    obtain ⟨f, mem, check⟩ := inventory.tickets t seen
    exact ⟨f, mem, pair f mem t check⟩

theorem FromSource.budget (sourceCheck : FromSource file source spec ts)
    (small : source.utf8ByteSize ≤ 9007199254740991) :
    ∃ p, Bound file source spec p ∧ Inventory p ts ∧
      (∀ f ∈ p, ∃ t ∈ ts, ReplayBudget f t p.budget) ∧
      (∀ t ∈ ts, ∃ f ∈ p, ReplayBudget f t p.budget) ∧
      ∀ n, n < p.budget ↔ ∃ f ∈ p, ∃ x, Admits f x ∧
        drive (concrete x) n (.visit f.body []) = none := by
  obtain ⟨p, h, inv⟩ := sourceCheck
  obtain ⟨functions, tickets⟩ := inv.budgets h small
  exact ⟨p, h, inv, functions, tickets, fun _ => h.budget_exhausted_iff small⟩

end JsProof.Values
