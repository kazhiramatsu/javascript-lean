import Contracts
import Frontend

/- Small proof language. The witness for a proof establishes nonemptiness.
   The witness for a refutation additionally has a checked completion. -/
set_option backward.match.sparseCases false

namespace JsProof

inductive Answer where
  | proved
  | refuted (actual : Completion)
  deriving Repr, Lean.ToExpr

structure Ticket where
  name : String
  offset : Nat
  exported : Bool
  sample : Args
  bound : Nat
  answer : Answer
  deriving Repr, Lean.ToExpr

def Matches (f : Function) (t : Ticket) : Prop :=
  f.name = t.name ∧ f.offset = t.offset ∧ f.exported = t.exported

def Uniform (p : Program) (f : Function) (n : Nat) :=
  ∀ vs, Admits f vs → CallsRespect p (start f vs) ∧
    ∃ out tr, Exec p (start f vs) out tr ∧ ∀ m ≥ n, run p m (start f vs) = .done out tr

def Claim (p : Program) (f : Function) (t : Ticket) : Prop :=
  Matches f t ∧ Total f ∧ Uniform p f t.bound ∧
    match t.answer with
    | .proved => Valid p f
    | .refuted out => Counterexample p f t.sample out ∧ ¬ Valid p f

inductive Inventory (p : Program) : List Function → List Ticket → Prop where
  | nil : Inventory p [] []
  | cons : Claim p f t → Inventory p fs ts → Inventory p (f :: fs) (t :: ts)

def FromSource (file src spec : String) (ts : List Ticket) : Prop :=
  ∃ p, Bound file src spec p ∧ Inventory p p ts

-- The file-level judgment is independent of the submitted tickets.
-- In particular, a counterexample rules out any other purported binding.
def Verified (file src spec : String) : Prop :=
  ∃ p, Bound file src spec p ∧ ∀ f ∈ p, Valid p f

def allProved : List Ticket → Bool
  | [] => true
  | t :: ts => match t.answer with
    | .proved => allProved ts
    | .refuted _ => false

private theorem unique_binding {file src spec : String} {p q : Program}
    (a : Bound file src spec p) (b : Bound file src spec q) : p = q := by
  obtain ⟨ds, es, raw, contracts, _, linked, _⟩ := a
  obtain ⟨ds', es', raw', contracts', _, linked', _⟩ := b
  cases Except.ok.inj (raw.symm.trans raw')
  cases Except.ok.inj (contracts.symm.trans contracts')
  exact Except.ok.inj (linked.symm.trans linked')

private theorem inventory_iff {p fs : Program} {ts : List Ticket} (h : Inventory p fs ts) :
    (∀ f ∈ fs, Valid p f) ↔ allProved ts = true := by
  induction h with
  | nil => exact ⟨fun _ => rfl, fun _ _ mem => by cases mem⟩
  | @cons f t rest more claim _ ih =>
    have summary := claim.2.2.2
    cases a : t.answer with
    | proved =>
      simp only [allProved, a] at summary ⊢
      constructor
      · intro valid
        exact ih.mp (fun g mem => valid g (List.mem_cons_of_mem _ mem))
      · intro ok g mem
        rcases List.mem_cons.mp mem with eq | tail
        · exact eq.symm ▸ summary
        · exact ih.mpr ok g tail
    | refuted out =>
      simp only [allProved, a] at summary ⊢
      exact ⟨fun valid => False.elim (summary.2 (valid f (.head _))), fun eq => by cases eq⟩

theorem file_iff {file src spec : String} {ts : List Ticket} (h : FromSource file src spec ts) :
    Verified file src spec ↔ allProved ts = true := by
  obtain ⟨p, bound, inv⟩ := h
  constructor
  · rintro ⟨q, other, all⟩
    cases unique_binding bound other
    exact (inventory_iff inv).mp all
  · intro ok
    exact ⟨p, bound, (inventory_iff inv).mpr ok⟩

def ForInputs : List Kind → (Args → Prop) → Prop
  | [], k => k []
  | .bigint :: ts, k => ∀ x : Int, ForInputs ts (fun vs => k (.big x :: vs))
  | .boolean :: ts, k => ∀ b : Bool, ForInputs ts (fun vs => k (.boolean b :: vs))

theorem forInputs_elim {ts : List Kind} {k : Args → Prop} {vs : Args}
    (h : ForInputs ts k) (typed : vs.map Value.kind = ts) : k vs := by
  subst ts
  induction vs generalizing k with
  | nil => exact h
  | cons v vs ih =>
    cases v with
    | big i => exact ih (k := fun xs => k (.big i :: xs)) (h i)
    | boolean b => exact ih (k := fun xs => k (.boolean b :: xs)) (h b)

def ResultOK (a : Answer) (actual wanted : Completion) : Prop :=
  match a with
  | .proved => actual = wanted
  | .refuted _ => True

def CheckAt (p : Program) (f : Function) (t : Ticket) (vs : Args) : Prop :=
  match condition f vs with
  | none => False
  | some false => True
  | some true =>
    match expected f vs, run p t.bound (start f vs) with
    | some wanted, .done actual tr => AllAllowed p tr ∧ ResultOK t.answer actual wanted
    | _, _ => False

def WitnessOK (p : Program) (f : Function) (t : Ticket) : Prop :=
  match t.answer with
  | .proved => True
  | .refuted actual =>
    (match run p t.bound (start f t.sample) with
     | .done out _ => out = actual
     | _ => False) ∧ expected f t.sample ≠ some actual

variable {p : Program} {f : Function} {t : Ticket} {vs : Args}

private theorem extract (h : CheckAt p f t vs) (pre : Admits f vs) :
    ∃ wanted out tr, expected f vs = some wanted ∧ run p t.bound (start f vs) = .done out tr ∧
      AllAllowed p tr ∧ ResultOK t.answer out wanted := by
  rw [CheckAt, pre.2] at h
  cases a : expected f vs <;> cases b : run p t.bound (start f vs) <;>
    simp only [a, b] at h <;> try contradiction
  exact ⟨_, _, _, rfl, rfl, h⟩

theorem certify (ids : Matches f t) (sat : Admits f t.sample)
    (all : ForInputs f.domain (CheckAt p f t)) (witness : WitnessOK p f t) :
    Claim p f t := by
  have checks (vs) (ty : Typed f vs) := forInputs_elim all ty
  have ok (vs) (pre : Admits f vs) := extract (checks vs pre.1) pre
  have total : Total f := by
    refine ⟨⟨_, sat⟩, ?_, ?_⟩
    · intro args ty
      have h := checks args ty
      cases a : condition f args with
      | none => rw [CheckAt, a] at h; contradiction
      | some => exact ⟨_, rfl⟩
    · intro args pre
      obtain ⟨_, _, _, defined, _⟩ := ok args pre
      exact ⟨_, defined⟩
  refine ⟨ids, total, ?_, ?_⟩
  · intro args pre
    obtain ⟨_, _, _, _, done, allowed, _⟩ := ok args pre
    exact ⟨respect_prefixes (sound done) allowed, _, _, sound done, fun _ h => run_mono done h⟩
  · cases verdict : t.answer with
    | proved =>
      refine ⟨total, ?_⟩
      intro args pre
      obtain ⟨_, _, _, post, done, allowed, eq⟩ := ok args pre
      simp only [verdict, ResultOK] at eq
      exact ⟨respect_prefixes (sound done) allowed, _, _, eq.symm ▸ post, sound done,
        fun _ h w => reproduce (sound done) h w⟩
    | refuted actual =>
      rw [WitnessOK, verdict] at witness
      obtain ⟨_, out, tr, _, done, _⟩ := ok _ sat
      simp only [done] at witness
      have bad : Counterexample p f t.sample actual :=
        ⟨sat, ⟨tr, witness.1 ▸ sound done⟩, witness.2⟩
      exact ⟨bad, refute bad⟩

end JsProof
