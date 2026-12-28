import Test262TryLoopSafety

/-!
The complete statement tree determines a unique action. An accepted Script reaches a protected block, ends normally and cannot have suppressed any Test262Error. Independent laws characterize the loop and protected actions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TryLoop
inductive Implements : Stmt → Code → Prop
  | simple : Implements (.simple a) (simple a)
  | sequence : Implements x a → Implements y b → Implements (.sequence x y) (sequence a b)
  | branch : Implements x a → Implements (.branch r op v x) (branch r op v a)
  | protect : Implements x a → Implements y b → Implements z c →
      Implements (.protect x k y fin z) (protect a k b fin c)
  | cycle : Implements x a → Implements (.cycle pre key n inc x) (cycle pre key n inc a)

theorem implements (p : Stmt) : Implements p (compile p) := by
  induction p with
  | simple => exact .simple
  | sequence _ _ first second => exact .sequence first second
  | branch _ _ _ _ yes => exact .branch yes
  | protect _ _ _ _ _ body h f => exact .protect body h f
  | cycle _ _ _ _ _ body => exact .cycle body

theorem Implements.unique (ok : Implements p f) : compile p = f := by
  induction ok with
  | simple => rfl
  | sequence _ _ first second => rw [compile,first,second]
  | branch _ yes => rw [compile,yes]
  | protect _ _ _ body h f => rw [compile,body,h,f]
  | cycle _ body => rw [compile,body]

theorem Implements.reject_prior (ok : Implements p f) (ran : f scope s = some out)
    (accepted : out.2.failed = 0) : s.failed = 0 := by
  rw [← ok.unique] at ran
  have le := monitored p scope _ _ ran
  rw [accepted] at le
  exact Nat.eq_zero_of_le_zero le

abbrev Program := Stmt

def check (p : Program) :=
  match compile p [] {} with
  | some (.normal _,s) => decide (0 < s.tries) && decide (s.failed = 0)
  | _ => false

def Observed (p : Program) : Prop :=
  ∃ f x s, Implements p f ∧ f [] {} = some (.normal x,s) ∧
    0 < s.tries ∧ s.failed = 0 ∧ Monitored f

theorem check_iff : check p = true ↔ Observed p := by
  constructor
  · intro h
    unfold check at h
    cases eq : compile p [] {} with
    | none => rw [eq] at h;cases h
    | some pair =>
      cases pair with
      | mk e s =>
        rw [eq] at h
        cases e with
        | normal x =>
          rw [Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at h
          exact ⟨_,x,s,implements _,eq,h.1,h.2,monitored _⟩
        | _ => cases h
  · rintro ⟨f,x,s,ok,ran,entered,passed,_⟩
    rw [check,ok.unique,ran]
    exact (show (decide (0 < s.tries) && decide (s.failed = 0)) = true from by
      rw [Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq];exact ⟨entered,passed⟩)

end JsProof.Test262.TryLoop
