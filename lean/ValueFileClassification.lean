import ValueCertificate
import ValueClassification
import ValueFrontend

/- Exact file verdicts for a bound program and a checked inventory.
   The answer of each ticket is linked to the analyzer. Resource budgets
   and other presentation fields play no role in classification. -/
set_option backward.match.sparseCases false

namespace JsProof.Values

def Ticket.blocked (t : Ticket) := match t.answer with
  | .blocked _ => true
  | _ => false

def Ticket.empty (t : Ticket) := match t.answer with
  | .empty => true
  | _ => false

def FileHas (file source spec : String) (property : Function → Prop) : Prop :=
  ∃ p, Bound file source spec p ∧ ∃ f ∈ p, property f

variable {f : Function} {t : Ticket}

theorem Checks.proved_iff (c : Checks f t) (ok : f.body.all Atom.supported = true) :
    t.proved = true ↔ Valid f := by
  rw [Ticket.proved,c.answer,← analyze_proved_iff ok]
  constructor
  · intro yes
    cases eq : analyze f <;> rw [eq] at yes <;> try contradiction
    exact ⟨_,rfl⟩
  · rintro ⟨_,eq⟩
    rw [eq]

theorem Checks.refuted_iff (c : Checks f t) (ok : f.body.all Atom.supported = true) :
    t.refuted = true ↔ (∃ x, Admits f x) ∧ Pure f ∧ ¬ Valid f := by
  rw [Ticket.refuted,c.answer,← analyze_refuted_iff ok]
  constructor
  · intro yes
    cases eq : analyze f <;> rw [eq] at yes <;> try contradiction
    exact ⟨_,rfl⟩
  · rintro ⟨_,eq⟩
    rw [eq]

theorem Checks.blocked_iff (c : Checks f t) (ok : f.body.all Atom.supported = true) :
    t.blocked = true ↔ ¬ Pure f := by
  rw [Ticket.blocked,c.answer,← analyze_blocked_iff ok]
  constructor
  · intro yes
    cases eq : analyze f <;> rw [eq] at yes <;> try contradiction
    exact ⟨_,rfl⟩
  · rintro ⟨_,eq⟩
    rw [eq]

theorem Checks.empty_iff (c : Checks f t) (ok : f.body.all Atom.supported = true) :
    t.empty = true ↔ ¬ ∃ x, Admits f x := by
  rw [Ticket.empty,c.answer,← analyze_empty_iff ok]
  cases analyze f <;> simp

-- A single admitted input can disagree with the contract while another
-- input escapes to a prototype. The latter blocks the whole function.
theorem Checks.counterexample_iff (c : Checks f t) (ok : f.body.all Atom.supported = true) :
    t.refuted = true ↔ Pure f ∧ ∃ x, Counterexample f x := by
  constructor
  · intro ref
    have claim := c.result
    unfold Ticket.refuted at ref
    cases eq : t.answer <;> rw [eq] at ref <;> try contradiction
    rw [eq] at claim
    exact ⟨claim.2.1,_,claim.1⟩
  · rintro ⟨pure,x,cx⟩
    exact (c.refuted_iff ok).mpr ⟨⟨x,cx.1⟩,pure,cx.invalid⟩

theorem Checks.lookup_iff (c : Checks f t) (ok : f.body.all Atom.supported = true) :
    t.blocked = true ↔ ∃ x, Admits f x ∧ ∃ key, Exec (concrete x) f.body (.prototype key) := by
  constructor
  · intro blocked
    have claim := c.result
    unfold Ticket.blocked at blocked
    cases eq : t.answer <;> rw [eq] at blocked <;> try contradiction
    rw [eq] at claim
    exact ⟨_,claim.1,claim.2.1⟩
  · rintro ⟨x,hx,key,run⟩
    apply (c.blocked_iff ok).mpr
    intro pure
    cases pure x hx _ run

private theorem any_ticket (test : Ticket → Bool) (ts : List Ticket) :
    ts.any test = true ↔ ∃ t ∈ ts, test t = true := by
  induction ts with
  | nil =>
    constructor
    · intro h; cases h
    · rintro ⟨_,h,_⟩; cases h
  | cons x xs ih =>
    rw [List.any_cons,Bool.or_eq_true,ih]
    constructor
    · rintro (hit|⟨t,mem,hit⟩)
      · exact ⟨x,.head _,hit⟩
      · exact ⟨t,.tail _ mem,hit⟩
    · rintro ⟨t,mem,hit⟩
      rcases List.mem_cons.mp mem with rfl|tail
      · exact .inl hit
      · exact .inr ⟨t,tail,hit⟩

variable {file source spec : String} {ts : List Ticket}

theorem FromSource.classified (h : FromSource file source spec ts)
    (small : source.utf8ByteSize ≤ 9007199254740991) :
    ∀ t ∈ ts, t.answer ≠ .unsupported ∧ t.answer ≠ .unresolved := by
  obtain ⟨p,bound,inventory⟩ := h
  intro t seen
  obtain ⟨f,mem,c⟩ := inventory.tickets t seen
  rw [c.answer]
  exact ⟨fun eq => (analyze_unsupported_iff f).mp eq (bound.supported small mem),
    analyze_resolved f⟩

theorem FromSource.all_proved_iff (h : FromSource file source spec ts)
    (small : source.utf8ByteSize ≤ 9007199254740991) :
    ts.all Ticket.proved = true ↔ Verified file source spec := by
  refine ⟨(file_result h).1,?_⟩
  obtain ⟨p,bound,inventory⟩ := h
  rintro ⟨q,other,valid⟩
  cases bound.unique other
  apply (checked_all _ _).mpr
  intro t seen
  obtain ⟨f,mem,c⟩ := inventory.tickets t seen
  exact (c.proved_iff (bound.supported small mem)).mpr (valid f mem)

private theorem any_iff (h : FromSource file source spec ts)
    (small : source.utf8ByteSize ≤ 9007199254740991)
    {test : Ticket → Bool} {property : Function → Prop}
    (law : ∀ {f t}, Checks f t → f.body.all Atom.supported = true →
      (test t = true ↔ property f)) :
    ts.any test = true ↔ FileHas file source spec property := by
  obtain ⟨p,bound,inventory⟩ := h
  rw [any_ticket]
  constructor
  · rintro ⟨t,seen,hit⟩
    obtain ⟨f,mem,c⟩ := inventory.tickets t seen
    exact ⟨p,bound,f,mem,(law c (bound.supported small mem)).mp hit⟩
  · rintro ⟨q,other,f,mem,hit⟩
    cases bound.unique other
    obtain ⟨t,seen,c⟩ := inventory.functions f mem
    exact ⟨t,seen,(law c (bound.supported small mem)).mpr hit⟩

theorem FromSource.any_refuted_iff (h : FromSource file source spec ts)
    (small : source.utf8ByteSize ≤ 9007199254740991) :
    ts.any Ticket.refuted = true ↔ FileHas file source spec
      (fun f => (∃ x, Admits f x) ∧ Pure f ∧ ¬ Valid f) :=
  any_iff h small Checks.refuted_iff

theorem FromSource.counterexample_iff (h : FromSource file source spec ts)
    (small : source.utf8ByteSize ≤ 9007199254740991) :
    ts.any Ticket.refuted = true ↔ FileHas file source spec
      (fun f => Pure f ∧ ∃ x, Counterexample f x) :=
  any_iff h small Checks.counterexample_iff

theorem FromSource.any_blocked_iff (h : FromSource file source spec ts)
    (small : source.utf8ByteSize ≤ 9007199254740991) :
    ts.any Ticket.blocked = true ↔ FileHas file source spec (fun f => ¬ Pure f) :=
  any_iff h small Checks.blocked_iff

theorem FromSource.lookup_iff (h : FromSource file source spec ts)
    (small : source.utf8ByteSize ≤ 9007199254740991) :
    ts.any Ticket.blocked = true ↔ FileHas file source spec
      (fun f => ∃ x, Admits f x ∧ ∃ key, Exec (concrete x) f.body (.prototype key)) :=
  any_iff h small Checks.lookup_iff

theorem FromSource.any_empty_iff (h : FromSource file source spec ts)
    (small : source.utf8ByteSize ≤ 9007199254740991) :
    ts.any Ticket.empty = true ↔ FileHas file source spec (fun f => ¬ ∃ x, Admits f x) :=
  any_iff h small Checks.empty_iff

theorem FromSource.counterexample_unblocked_iff (h : FromSource file source spec ts)
    (small : source.utf8ByteSize ≤ 9007199254740991) (clean : ts.any Ticket.blocked = false) :
    ts.any Ticket.refuted = true ↔ FileHas file source spec (fun f => ∃ x, Counterexample f x) := by
  rw [h.counterexample_iff small]
  constructor
  · rintro ⟨p,bound,f,mem,_,cx⟩
    exact ⟨p,bound,f,mem,cx⟩
  · rintro ⟨p,bound,f,mem,cx⟩
    refine ⟨p,bound,f,mem,?_,cx⟩
    have iso := isolated_iff (bound.supported small mem)
    apply iso.mp
    cases e : f.isolated with
    | true => rfl
    | false =>
      have external : ¬ Pure f := fun pure => Bool.noConfusion (e.symm.trans (iso.mpr pure))
      have blocked := (h.any_blocked_iff small).mpr ⟨p,bound,f,mem,external⟩
      exact Bool.noConfusion (clean.symm.trans blocked)

private theorem FileHas.invalid {property : Function → Prop}
    (hit : FileHas file source spec property) (bad : ∀ f, property f → ¬ Valid f) :
    ¬ Verified file source spec := by
  obtain ⟨p,bound,f,mem,found⟩ := hit
  rintro ⟨q,other,valid⟩
  cases bound.unique other
  exact bad f found (valid f mem)

-- A failed file may have several causes on different declarations.
-- Only refuted implies a mismatch on an isolated admitted input.
theorem FromSource.invalid_iff (h : FromSource file source spec ts)
    (small : source.utf8ByteSize ≤ 9007199254740991) :
    ¬ Verified file source spec ↔
      ts.any Ticket.refuted = true ∨ ts.any Ticket.blocked = true ∨ ts.any Ticket.empty = true := by
  constructor
  · intro invalid
    by_cases ref : ts.any Ticket.refuted = true
    · exact .inl ref
    by_cases blocked : ts.any Ticket.blocked = true
    · exact .inr (.inl blocked)
    by_cases empty : ts.any Ticket.empty = true
    · exact .inr (.inr empty)
    apply False.elim
    apply invalid
    apply (h.all_proved_iff small).mp
    apply (checked_all _ _).mpr
    intro t seen
    obtain ⟨supported,resolved⟩ := h.classified small t seen
    cases eq : t.answer with
    | proved => rw [Ticket.proved,eq]
    | refuted =>
      exact False.elim (ref ((any_ticket _ _).mpr ⟨t,seen,by rw [Ticket.refuted,eq]⟩))
    | blocked =>
      exact False.elim (blocked ((any_ticket _ _).mpr ⟨t,seen,by rw [Ticket.blocked,eq]⟩))
    | empty =>
      exact False.elim (empty ((any_ticket _ _).mpr ⟨t,seen,by rw [Ticket.empty,eq]⟩))
    | unsupported => exact False.elim (supported eq)
    | unresolved => exact False.elim (resolved eq)
  · rintro (ref|blocked|empty)
    · exact (file_result h).2 ref
    · exact ((h.any_blocked_iff small).mp blocked).invalid (fun _ ext v => ext (valid_pure v))
    · exact ((h.any_empty_iff small).mp empty).invalid (fun _ none v => none v.1)

end JsProof.Values
