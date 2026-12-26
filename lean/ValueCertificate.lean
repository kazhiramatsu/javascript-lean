import ValueDecision
import ValueBudget
import ValueFrontend

/- A checked inventory follows the declaration order in the actual source.
   The external checker binds each verdict, offset and budget to its function.
   Unknowns are distinct from both a theorem of validity and a refutation. -/
set_option backward.match.sparseCases false

namespace JsProof.Values

deriving instance Lean.ToExpr for Output

abbrev Observation := Output Datum × Output Datum

def outcomes (f : Function) : Verdict → Option Observation
  | .refuted x | .blocked x => some (f.actual x, f.post.result x)
  | _ => none

structure Ticket where
  name : String
  param : String
  offset : Nat
  exported : Bool
  bound : Nat
  budget : Nat
  answer : Verdict
  observed : Option Observation
  deriving Repr, Lean.ToExpr

def ticket (f : Function) : Ticket :=
  let result := analyze f
  ⟨f.name, f.param, f.offset, f.exported, f.body.bound, f.budget, result, outcomes f result⟩

structure Checks (f : Function) (t : Ticket) : Prop where
  name : t.name = f.name
  param : t.param = f.param
  offset : t.offset = f.offset
  exported : t.exported = f.exported
  bound : t.bound = f.body.bound
  budget : t.budget = f.budget
  answer : t.answer = analyze f
  observed : t.observed = outcomes f t.answer
  runs : Uniform f
  result : Claim f t.answer

inductive Inventory : Program → List Ticket → Prop where
  | nil : Inventory [] []
  | cons : Checks f t → Inventory fs ts → Inventory (f :: fs) (t :: ts)

theorem certify (p : Program) : Inventory p (p.map ticket) := by
  induction p with
  | nil => exact .nil
  | cons f _ ih =>
    exact .cons ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, uniform f, analyze_sound f⟩ ih

def Ticket.proved (t : Ticket) := match t.answer with
  | .proved _ => true
  | _ => false

def Ticket.refuted (t : Ticket) := match t.answer with
  | .refuted _ => true
  | _ => false

def FromSource (file source spec : String) (ts : List Ticket) : Prop :=
  ∃ p, Bound file source spec p ∧ Inventory p ts

def Verified (file source spec : String) : Prop :=
  ∃ p, Bound file source spec p ∧ ∀ f ∈ p, Valid f

variable {p : Program} {ts : List Ticket} {file source spec : String}

theorem Inventory.count (h : Inventory p ts) : p.length = ts.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

theorem Inventory.functions (h : Inventory p ts) :
    ∀ f ∈ p, ∃ t ∈ ts, Checks f t := by
  induction h with
  | nil => intro _ mem; cases mem
  | @cons f t _ _ checked _ ih =>
    intro x mem
    rcases List.mem_cons.mp mem with rfl|more
    · exact ⟨t, .head _, checked⟩
    · obtain ⟨other,mem,ok⟩ := ih x more
      exact ⟨other, .tail _ mem, ok⟩

theorem Inventory.tickets (h : Inventory p ts) :
    ∀ t ∈ ts, ∃ f ∈ p, Checks f t := by
  induction h with
  | nil => intro _ mem; cases mem
  | @cons f t _ _ checked _ ih =>
    intro x mem
    rcases List.mem_cons.mp mem with rfl|more
    · exact ⟨f, .head _, checked⟩
    · obtain ⟨other,mem,ok⟩ := ih x more
      exact ⟨other, .tail _ mem, ok⟩

theorem Inventory.success (h : Inventory p ts) (all : ts.all Ticket.proved = true) :
    ∀ f ∈ p, Valid f := by
  intro f mem
  obtain ⟨t,seen,proof⟩ := h.functions f mem
  have yes := (checked_all _ _).mp all t seen
  have result := proof.result
  unfold Ticket.proved at yes
  cases answer : t.answer <;> rw [answer] at yes <;> try contradiction
  rw [answer] at result
  exact result.2.1

theorem Inventory.failure (h : Inventory p ts) (someBad : ts.any Ticket.refuted = true) :
    ∃ f ∈ p, ∃ x, Counterexample f x := by
  induction h with
  | nil => cases someBad
  | @cons f t _ _ checked _ ih =>
    rw [List.any_cons] at someBad
    cases bad : t.refuted with
    | false =>
      rw [bad] at someBad
      obtain ⟨g,mem,w⟩ := ih someBad
      exact ⟨g, .tail _ mem, w⟩
    | true =>
      have result := checked.result
      unfold Ticket.refuted at bad
      cases answer : t.answer <;> rw [answer] at bad <;> try contradiction
      rw [answer] at result
      exact ⟨f, .head _, _, result.1⟩

theorem source_claims (bound : Bound file source spec p) (checked : p.map ticket = ts) :
    FromSource file source spec ts := by
  subst ts
  exact ⟨p, bound, certify p⟩

-- Deliberately two implications. An undecided function cannot establish
-- either direction. A checked counterexample remains valid in a mixed file.
theorem file_result (checked : FromSource file source spec ts) :
    (ts.all Ticket.proved = true → Verified file source spec) ∧
    (ts.any Ticket.refuted = true → ¬ Verified file source spec) := by
  obtain ⟨p, bound, inventory⟩ := checked
  constructor
  · intro all
    exact ⟨p, bound, inventory.success all⟩
  · rintro anyBad ⟨q, other, all⟩
    cases bound.unique other
    obtain ⟨f,mem,x,counter⟩ := inventory.failure anyBad
    exact counter.invalid (all f mem)

end JsProof.Values
