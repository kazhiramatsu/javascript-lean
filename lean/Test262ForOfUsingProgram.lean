import Test262ForOfUsingWrites

/-!
The goals distinguish ordinary Scripts, asynchronous Scripts with
a host report, and dependency-free Modules with top-level Await. Passing
the executable check is equivalent to satisfying all observed calls
and the required final completion for the selected goal.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForOf.Using
inductive Goal where
  | ordinary | asyncScript | asyncModule
  deriving DecidableEq, Lean.ToExpr

def Goal.kind : Goal → Hint
  | .ordinary => .sync
  | .asyncScript | .asyncModule => .async

inductive Program where
  | tdz
  | capture (items wants : List Nat)
  deriving DecidableEq, Lean.ToExpr

def blocked (g : Goal) : Prop :=
  g ≠ .asyncModule ∧
  (∀ h old, head h old = some (.referenceError,h,[])) ∧
  (g = .asyncScript → ∀ h old, Done h old)

def Observed (kind : Hint) (items wants : List Nat) : Prop :=
  items.length = 3 ∧ ∃ t fs seen,
    History kind [] initial items t fs seen ∧
    Lexical.answers (wants.map value) = collectAt t (store 0 [] fs) 0 3

def Verified (g : Goal) : Program → Prop
  | .tdz => blocked g
  | .capture xs ys => g ≠ .asyncScript ∧ Observed g.kind xs ys

def check (g : Goal) : Program → Bool
  | .tdz => decide (g ≠ .asyncModule)
  | .capture xs ys => decide (g ≠ .asyncScript) && decide (xs.length = 3) && decide (xs = ys)

theorem reflect_values (xs ys : List Nat)
    (same : Lexical.answers (xs.map value) = Lexical.answers (ys.map value)) :
    xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> first | rfl | cases same
  | cons x xs ih =>
    cases ys with
    | nil => cases same
    | cons y ys =>
      change some (.normal (value x)) :: Lexical.answers (xs.map value) =
        some (.normal (value y)) :: Lexical.answers (ys.map value) at same
      obtain ⟨v,rest⟩ := List.cons.inj same
      have eq : x = y := by
        by_cases eq : x = y
        · exact eq
        · exact False.elim (distinct_value eq (Lexical.Answer.normal.inj (Option.some.inj v)))
      rw [eq,ih ys rest]

theorem observed_iff (kind xs ys) :
    Observed kind xs ys ↔ xs.length = 3 ∧ xs = ys := by
  constructor
  · rintro ⟨size,t,fs,seen,run,saved⟩
    have eq := run.saved_calls
    rw [size] at eq
    exact ⟨size,reflect_values _ _ (eq.symm.trans saved.symm)⟩
  · rintro ⟨size,rfl⟩
    have run := exact_history kind [] initial xs
    have eq := run.saved_calls
    rw [size] at eq
    exact ⟨size,_,_,_,run,eq.symm⟩

theorem check_iff (g p) : check g p = true ↔ Verified g p := by
  cases p with
  | tdz =>
    rw [check,Verified,decide_eq_true_iff]
    exact ⟨fun ok => ⟨ok,head_failure,fun _ => once⟩,fun ok => ok.1⟩
  | capture xs ys =>
    rw [check,Verified,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_iff,
      decide_eq_true_iff,decide_eq_true_iff,observed_iff,and_assoc]

end JsProof.Test262.ForOf.Using
