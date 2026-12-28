import Test262IfChoiceSemantics

/-!
The branch relation and the protected-statement relation are used at every AST node. A certificate requires a reached test, no constructed harness error including any internally caught one, and normal Script completion with undefined.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.IfChoice
open GeneratorMeta (unpack repack)

inductive Implements : Stmt → Code → Prop where
  | simple : Implements (.simple a) (fun scope => a.act scope)
  | seq : Implements a f → Implements b g → Implements (.seq a b) (sequence f g)
  | branch : Implements a f → Implements b g →
      Implements (.branch e a b) (branch e f g)
  | attempt : Implements a f → Implements b g → Implements (.attempt a b) (attempt f g)

theorem implements (p : Stmt) : Implements p (compile p) := by
  induction p with
  | simple => exact .simple
  | seq _ _ first next => exact .seq first next
  | branch _ _ _ yes no => exact .branch yes no
  | attempt _ _ body handler => exact .attempt body handler

theorem Implements.unique {p f} (hit : Implements p f) : compile p = f := by
  induction hit with
  | simple => rfl
  | seq _ _ first second => rw [compile,first,second]
  | branch _ _ yes no => rw [compile,yes,no]
  | attempt _ _ body handler => rw [compile,body,handler]

theorem failed_prefix {p q scope s x t out}
    (first : compile p scope s = some (.normal x,t))
    (rest : sequence (compile p) (compile q) scope s = some out)
    (clean : out.2.failed = 0) : t.failed = 0 := by
  unfold sequence at rest
  rw [first] at rest
  have bound : t.failed ≤ out.2.failed := by
    cases x with
    | none => exact safe q _ _ _ rest
    | some v =>
      change (do pure (TryFlow.restore v (← compile q scope t))) = some out at rest
      obtain ⟨_,hit,eq⟩ := unpack rest
      cases eq
      have keep := safe q _ _ _ hit
      exact keep
  rw [clean] at bound
  exact Nat.eq_zero_of_le_zero bound

abbrev Program := Stmt

def check (p : Program) := match compile p none {} with
  | some (.normal (some (.primitive .undef)),s) => decide (0 < s.tested) && decide (s.failed = 0)
  | _ => false

def Observed (p : Program) : Prop :=
  ∃ f s, Implements p f ∧ f none {} = some (.normal (some .undef),s) ∧
    0 < s.tested ∧ s.failed = 0 ∧ Safe f

theorem check_iff {p} : check p = true ↔ Observed p := by
  constructor
  · intro h
    unfold check at h
    cases eq : compile p none {} with
    | none => rw [eq] at h;cases h
    | some pair =>
      rw [eq] at h
      obtain ⟨r,t⟩ := pair
      cases r with
      | normal slot =>
        cases slot with
        | some x =>
          cases x with
          | primitive d =>
            cases d with
            | undef =>
              rw [Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at h
              exact ⟨_,t,implements _,eq,h.1,h.2,safe _⟩
            | _ => cases h
          | _ => cases h
        | none => cases h
      | _ => cases h
  · rintro ⟨f,s,proof,ran,tested,clean,_⟩
    rw [check,proof.unique,ran]
    exact (show (decide (0 < s.tested) && decide (s.failed = 0)) = true from by
      rw [Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq];exact ⟨tested,clean⟩)

end JsProof.Test262.IfChoice
