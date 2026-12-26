import DescentContract

/-!
A ticket carries the exact execution at a sample, the linear cost
coefficients and the decision. The theorem connects the full source
and specification to the decision for all inputs on the progression.
-/

set_option backward.match.sparseCases false

namespace JsProof.Descent

deriving instance Lean.ToExpr for Quadratic.Witness
deriving instance Lean.ToExpr for Quadratic.Decision

structure LinearCost where
  perCall : Nat
  constant : Nat
  deriving Repr, Lean.ToExpr

def LinearCost.eval (shape : LinearCost) (depth : Nat) :=
  shape.perCall * depth + shape.constant

def measured : LinearCost := ⟨cost 1 - cost 0, cost 0⟩

theorem measured_exact (k : Nat) : measured.eval k = cost k := rfl

structure Ticket where
  answer : Quadratic.Decision
  sample : Quadratic.Witness
  cost : LinearCost
  deriving Repr, Lean.ToExpr

def ticket (p : Program) : Ticket :=
  let decision := p.post.check p.scheme
  let sample := match decision with
    | .refuted w => w
    | _ => p.post.witness p.scheme 0
  ⟨decision, sample, measured⟩

def Ticket.proved (t : Ticket) : Bool :=
  match t.answer with
  | .proved => true
  | _ => false

def Ticket.refuted (t : Ticket) : Bool :=
  match t.answer with
  | .refuted _ => true
  | _ => false

inductive Conclusion (p : Program) : Ticket → Prop where
  | yes : Total p.scheme.body p.scheme.Reaches p.post.post →
      Conclusion p ⟨.proved, p.post.witness p.scheme 0, measured⟩
  | no : p.post.Minimal p.scheme w → Conclusion p ⟨.refuted w, w, measured⟩

theorem certify (p : Program) : Conclusion p (ticket p) := by
  unfold ticket
  cases result : p.post.check p.scheme with
  | unsupported => exact False.elim (((p.post.unsupported_iff p.scheme).mp result) rfl)
  | proved => exact .yes ((p.post.proved_iff p.scheme).mp result).2
  | refuted w => exact .no (Quadratic.exposes result)

def Verified (file source spec : String) : Prop :=
  ∃ p, Bound file source spec p ∧ Total p.scheme.body p.scheme.Reaches p.post.post

def HasCounterexample (file source spec : String) : Prop :=
  ∃ p x actual steps, Bound file source spec p ∧
    Counterexample p.scheme.body p.scheme.Reaches p.post.post x actual steps

theorem disjoint {file source spec} (yes : Verified file source spec)
    (no : HasCounterexample file source spec) : False := by
  obtain ⟨_, a, valid⟩ := yes
  obtain ⟨_, _, _, _, b, bad⟩ := no
  cases a.unique b
  exact bad.refutes valid

/-- Positive tickets exhibit a genuine input. Negative tickets exhibit
    the smallest allowed failing input. Both include the two sides of
    the integer equality and an actual execution at the stated cost. -/
structure FromSource (file source spec : String) (p : Program) (t : Ticket) : Prop where
  binding : Bound file source spec p
  reduced : ticket p = t
  conclusion : Conclusion p t
  details : t.sample = p.post.witness p.scheme t.sample.depth
  admitted : p.scheme.Reaches t.sample.input
  observed : Source.Executes source t.sample.input t.sample.actual t.sample.steps
  linear : ∀ depth, t.cost.eval depth = cost depth
  runs : ∀ depth fuel,
    run p.scheme.body fuel (start p.scheme.body (p.scheme.input depth)) =
      if t.cost.eval depth ≤ fuel then .done (.big (p.scheme.fold depth)) else .exhausted
  trace : ∀ depth, Source.Executes source (p.scheme.input depth)
      (p.scheme.fold depth) (t.cost.eval depth)
  misses : ∀ x, Source.Divergent source x ↔ ¬ p.scheme.Reaches x

variable {file source spec : String} {p : Program} {t : Ticket}

theorem source_claims (binding : Bound file source spec p) (reduced : ticket p = t) :
    FromSource file source spec p t := by
  subst t
  have result := certify p
  have sample : (ticket p).sample = p.post.witness p.scheme (ticket p).sample.depth := by
    unfold ticket
    cases d : p.post.check p.scheme with
    | unsupported | proved => rfl
    | refuted w => exact (Quadratic.exposes d).details
  refine ⟨binding, rfl, result, sample, ?_, ?_, measured_exact, ?_, ?_, ?_⟩
  · rw [sample]
    exact ⟨_, rfl⟩
  · rw [sample]
    exact ⟨p.declaration, binding.parsed, p.scheme.exact_steps _⟩
  · intro depth fuel
    exact Steps.budget (p.scheme.exact_steps depth) fuel
  · intro depth
    exact ⟨p.declaration, binding.parsed, p.scheme.exact_steps depth⟩
  · exact binding.parsed.divergent_iff

def FileResult (file source spec : String) (p : Program) (t : Ticket) : Prop :=
  (t.proved = true ↔ Verified file source spec) ∧
  (t.refuted = true ↔ HasCounterexample file source spec) ∧
  (t.proved = true → t.sample.depth = 0 ∧ t.sample.lhs = t.sample.rhs) ∧
  (t.refuted = true → p.post.Minimal p.scheme t.sample) ∧
  (t.proved = true ∨ t.refuted = true)

theorem FromSource.file_result (h : FromSource file source spec p t) :
    FileResult file source spec p t := by
  have bound := h.binding
  cases h.conclusion with
  | yes valid =>
    have good : Verified file source spec := ⟨p, bound, valid⟩
    have equal := ((p.post.total_iff p.scheme).mp valid) 0
    exact ⟨⟨fun _ => good, fun _ => rfl⟩,
      ⟨fun bad => (by cases bad), fun bad => False.elim (disjoint good bad)⟩,
      fun _ => ⟨rfl, equal⟩, fun bad => (by cases bad), .inl rfl⟩
  | no minimal =>
    have bad : HasCounterexample file source spec :=
      ⟨p, _, _, _, bound, minimal.counterexample⟩
    exact ⟨⟨fun good => (by cases good), fun good => False.elim (disjoint good bad)⟩,
      ⟨fun _ => bad, fun _ => rfl⟩, fun good => (by cases good),
      fun _ => minimal, .inr rfl⟩

end JsProof.Descent
