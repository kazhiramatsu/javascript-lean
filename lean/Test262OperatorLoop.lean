import Test262OperatorTrial

/-!
For a loop with fixed length n the success witness has a branch for
every i below n. The local index is initialized again on entry into an
inner loop. Nothing in a body can write a table or read a stale index.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.OperatorTable

structure Program where
  initial : List Setup
  loops : List Loop
  trial : Trial
  deriving Lean.ToExpr

def every (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => every p n && p n

theorem every_iff {p : Nat → Bool} :
    every p n = true ↔ ∀ i, i < n → p i = true := by
  induction n with
  | zero => exact ⟨fun _ i h => (Nat.not_lt_zero i h).elim,fun _ => rfl⟩
  | succ n ih =>
    rw [every,Bool.and_eq_true,ih]
    constructor
    · intro h i hi
      cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with
      | inl e => exact e.symm ▸ h.2
      | inr lt => exact h.1 i lt
    · intro h
      exact ⟨fun i lt => h i (Nat.lt_succ_of_lt lt),h n (Nat.lt_succ_self n)⟩

def verify (s : Store) (trial : Trial) : List Loop → Counters → Bool
  | [],c => trial.check s c
  | l::ls,c =>
    match l.bound s c with
    | none => false
    | some n => every (fun i => verify s trial ls ((l.index,i)::c)) n

inductive Runs (s : Store) (trial : Trial) : List Loop → Counters → Prop where
  | leaf (pass : trial.Passed s c) : Runs s trial [] c
  | loop (bound : l.bound s c = some n)
      (all : ∀ i, i < n → Runs s trial ls ((l.index,i)::c)) :
      Runs s trial (l::ls) c

theorem verify_iff : verify s trial ls c = true ↔ Runs s trial ls c := by
  constructor
  · induction ls generalizing c with
    | nil => exact fun h => .leaf (Trial.checked.mp h)
    | cons l ls ih =>
      intro h
      rw [verify] at h
      cases b : l.bound s c with
      | none => rw [b] at h; cases h
      | some n =>
        rw [b] at h
        exact .loop b fun i hi => ih (every_iff.mp h i hi)
  · intro good
    induction good with
    | leaf pass => exact Trial.checked.mpr pass
    | loop bound _ ih =>
      rw [verify,bound]
      exact every_iff.mpr ih

-- A path selects any one tuple of active loop counters in program
-- order. Its completion witness is independent of how verification
-- traverses the product.
inductive Path (s : Store) : List Loop → Counters → Counters → Prop where
  | done : Path s [] c c
  | next (bound : l.bound s c = some n) (active : i < n)
      (more : Path s ls ((l.index,i)::c) d) : Path s (l::ls) c d

theorem Runs.at_path (h : Runs s trial ls c) (path : Path s ls c d) :
    trial.Passed s d := by
  induction path with
  | done => cases h with | leaf pass => exact pass
  | next bound active _ ih =>
    cases h with
    | loop b all =>
      cases Option.some.inj (bound.symm.trans b)
      exact ih (all _ active)

theorem Runs.nonempty (h : Runs s trial ls c) : ∃ d, Path s ls c d := by
  induction h with
  | leaf => exact ⟨_,.done⟩
  | loop bound _ ih =>
    have pos := (Loop.size bound).1
    obtain ⟨d,path⟩ := ih 0 pos
    exact ⟨d,.next bound pos path⟩

def check (p : Program) : Bool :=
  match setup p.initial [] with
  | none => false
  | some s => verify s p.trial p.loops []

def Complete (p : Program) : Prop :=
  ∃ s, Initialized p.initial [] s ∧ Runs s p.trial p.loops []

theorem checked {p : Program} : check p = true ↔ Complete p := by
  unfold check Complete
  constructor
  · intro h
    cases e : setup p.initial [] with
    | none => rw [e] at h; cases h
    | some s => rw [e] at h; exact ⟨s,setup_iff.mp e,verify_iff.mp h⟩
  · rintro ⟨s,init,runs⟩
    rw [setup_iff.mpr init]
    exact verify_iff.mpr runs

end JsProof.Test262.OperatorTable
