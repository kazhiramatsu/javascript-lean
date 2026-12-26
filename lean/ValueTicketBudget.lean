import ValueProgramBudget

/- The exact budget exposed to clients is read from the checked tickets.
   Match it to the source-derived program before stating either direction
   of the fuel guarantee. -/
set_option backward.match.sparseCases false

namespace JsProof.Values

def Ticket.maximum : List Ticket → Nat
  | [] => 0
  | t :: rest => max t.budget (Ticket.maximum rest)

variable {file source spec : String} {p : Program} {ts : List Ticket}
  {f : Function} {t : Ticket} {n : Nat}

theorem Ticket.maximum_le_iff :
    Ticket.maximum ts ≤ n ↔ ∀ t ∈ ts, t.budget ≤ n := by
  induction ts with
  | nil =>
    constructor
    · intro _ _ h; cases h
    · intro _; exact Nat.zero_le _
  | cons t ts ih =>
    rw [maximum, Nat.max_le, ih]
    constructor
    · intro h u mem
      rcases List.mem_cons.mp mem with rfl | tail
      · exact h.1
      · exact h.2 u tail
    · intro h
      exact ⟨h t (.head _), fun u tail => h u (.tail _ tail)⟩

theorem Checks.ticket_le_bound (checked : Checks f t) : t.budget ≤ t.bound := by
  rw [checked.budget]
  exact checked.budget_le

theorem Checks.budget_iff (checked : Checks f t) (ok : f.body.all Atom.supported = true) :
    t.budget ≤ n ↔ ∀ x, Admits f x →
      drive (concrete x) n (.visit f.body []) = some (f.actual x) := by
  rw [checked.budget]
  exact Function.budget_iff ok

theorem Checks.budget_exhausted_iff (checked : Checks f t)
    (ok : f.body.all Atom.supported = true) :
    n < t.budget ↔ ∃ x, Admits f x ∧ drive (concrete x) n (.visit f.body []) = none := by
  rw [checked.budget]
  exact Function.budget_exhausted_iff ok

theorem Checks.budget_claim (checked : Checks f t) : BudgetClaim f t.budget t.answer := by
  rw [checked.budget, checked.answer]
  exact analyze_budget f (Nat.le_refl _)

theorem Inventory.maximum (inventory : Inventory p ts) : Ticket.maximum ts = p.budget := by
  induction inventory with
  | nil => rfl
  | cons checked _ ih =>
    rw [Ticket.maximum, Program.budget, checked.budget, ih]

def SourceBudget (file source spec : String) (ts : List Ticket) : Prop :=
  ∃ p, Bound file source spec p ∧ Inventory p ts ∧ Ticket.maximum ts = p.budget ∧
    ∀ n, (Ticket.maximum ts ≤ n ↔ ∀ f ∈ p, ∀ x, Admits f x →
      drive (concrete x) n (.visit f.body []) = some (f.actual x)) ∧
      (n < Ticket.maximum ts ↔ ∃ f ∈ p, ∃ x, Admits f x ∧
        drive (concrete x) n (.visit f.body []) = none)

theorem FromSource.maximum (checked : FromSource file source spec ts)
    (small : source.utf8ByteSize ≤ 9007199254740991) : SourceBudget file source spec ts := by
  obtain ⟨program, h, inventory⟩ := checked
  refine ⟨program, h, inventory, inventory.maximum, ?_⟩
  intro n
  rw [inventory.maximum]
  exact ⟨h.budget_iff small, h.budget_exhausted_iff small⟩

end JsProof.Values
